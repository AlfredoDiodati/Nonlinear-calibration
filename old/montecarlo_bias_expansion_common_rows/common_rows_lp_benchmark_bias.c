/*
The finite-sample bias of every benchmark run's own response vectors, by the
circular block bootstrap of its series, docs/bias_expansion_requirements.md,
Section 6, as it would be computed on the US data: from that one series and
nothing else.

Benchmarks: runs 0 .. n - REFERENCE_RUNS - 1 of every configuration (0 to 899),
under the two common-rows local projections of montecarlo/common_rows_lp.h.
For each benchmark and model:

1. The series' rows, its estimate beta_d (with refinement) and d_d, as in
   montecarlo/common_rows_lp_build.c. A row is one window of 19 consecutive
   periods, so a row is a lag vector Y_i of Section 6, step 1. The weight F_t
   of the state-dependent model is computed once on the benchmark's own
   series and travels with its row, as data.
2. The block length: for every horizon h = 1..15, every equation k and every
   first-lag coefficient a (5 linear, 10 state-dependent: the coefficients the
   responses depend on with d held fixed), the series
   q_(t,a) = x_(t,a) (x_t' beta_d - y_(t,k)) over the rows, the per-row
   gradient of that regression at the estimate; the Politis-White rule of
   montecarlo/block_bootstrap.h on each (a series with no variance is left
   out); the median of the lengths, a half rounded up.
3. Draws of the circular block bootstrap of the rows at that length, each
   refitted on its rows without refinement, its responses formed with d
   held at d_d. Draws in steps of 1000, from 1000 to 10000, stopping at the
   first step where every entry's Monte Carlo standard error s / sqrt(B) is
   at most 0.1 |b_d| (s the standard deviation of the entry over the draws,
   divisor B - 1). A draw whose design has no Cholesky factor is drawn again
   and counted.
4. b_d = mean over the draws of the responses minus the responses at beta_d.
   Horizon 0, d itself, has b_d 0.

The linear and the state-dependent model each have their own length and their
own draws. Seeds: rng_new(BOOTSTRAP_SEED, (cop number * benchmark runs + run)
* 2 + model), BOOTSTRAP_SEED 20261128.

Writes, under out/montecarlo/bias_expansion/ (montecarlo/bias_expansion_files.h),
benchmark_bias_lin.f32, benchmark_bias_nl.f32 and
benchmark_bootstrap_settings.i32. Resumable by configuration: a configuration
is listed in benchmark_bias_progress.txt once its rows are written back, and a
rerun skips the ones listed. The headers are written when every configuration
is done. Every hardware thread, the benchmarks of one configuration side by
side.
*/

#include "montecarlo/bias_expansion_files.h"
#include "montecarlo/block_bootstrap.h"
#include <cblas.h>

#ifndef BOOTSTRAP_SEED
#define BOOTSTRAP_SEED 20261128
#endif
#ifndef BOOTSTRAP_STEP
#define BOOTSTRAP_STEP 1000
#endif
#ifndef BOOTSTRAP_MAX
#define BOOTSTRAP_MAX 10000
#endif
#ifndef SAMPLE_LIMIT
#define SAMPLE_LIMIT 1000000
#endif
#ifndef RUN_LIMIT
#define RUN_LIMIT 1000000
#endif
#define N_SETTINGS 4
#define PROGRESS_NAME "benchmark_bias_progress.txt"

/* One thread's buffers, sized for the larger model. */
typedef struct {
    int *rows, *counts;
    double *z;
    int *lengths;
    Mat residual;
    double *gram, *cross, *scale;
    mreal *beta;
    double *response, *sum, *sum_squares;
} Work;

static Work work_new(int n_rows) {
    const int n = common_rows_n_regressors(COMMON_ROWS_NL), q = COMMON_ROWS_N_TARGETS;
    const int dim = common_rows_response_dim(COMMON_ROWS_NL);
    Work w;
    w.rows = malloc((size_t)n_rows * sizeof(int));
    w.counts = malloc((size_t)n_rows * sizeof(int));
    w.z = malloc((size_t)n_rows * sizeof(double));
    w.lengths = malloc((size_t)COMMON_ROWS_HOR * COMMON_ROWS_K * 2 * COMMON_ROWS_K * sizeof(int));
    w.residual = mat_new(n_rows, q);
    w.gram = malloc((size_t)n * n * sizeof(double));
    w.cross = malloc((size_t)n * q * sizeof(double));
    w.scale = malloc((size_t)n * sizeof(double));
    w.beta = malloc((size_t)n * q * sizeof(mreal));
    w.response = malloc((size_t)dim * sizeof(double));
    w.sum = malloc((size_t)dim * sizeof(double));
    w.sum_squares = malloc((size_t)dim * sizeof(double));
    assert(w.rows && w.counts && w.z && w.lengths && w.gram && w.cross && w.scale && w.beta && w.response && w.sum
           && w.sum_squares);
    return w;
}

static void work_free(Work *w) {
    free(w->rows);
    free(w->counts);
    free(w->z);
    free(w->lengths);
    mat_free(w->residual);
    free(w->gram);
    free(w->cross);
    free(w->scale);
    free(w->beta);
    free(w->response);
    free(w->sum);
    free(w->sum_squares);
}

/* The model's design of the benchmark. */
static Mat model_design(const CommonRowsDesign *design, int model) {
    return model == COMMON_ROWS_LIN ? design->x_lin : design->x_nl;
}

/* Step 2: the median Politis-White length over the first-lag gradient series. */
static int block_length(int model, const CommonRowsDesign *design, const mreal *beta, Work *w) {
    const int K = COMMON_ROWS_K, q = COMMON_ROWS_N_TARGETS, m = design->n_rows;
    Mat x = model_design(design, model);
    const int n = x.c;
    Mat residual = mat_slice(w->residual, 0, m, 0, q);
    for (int i = 0; i < m * q; i++) residual.d[i] = design->targets.d[i];
    mat_gemm(0, 0, m, q, n, -1, x.d, x.stride, beta, q, 1, residual.d, residual.stride);
    int count = 0;
    for (int h = 1; h <= COMMON_ROWS_HOR; h++)
        for (int k = 0; k < K; k++)
            for (int s = 0; s < common_rows_n_states(model); s++)
                for (int a = 0; a < K; a++) {
                    int column = common_rows_first_lag_column(s, a);
                    for (int t = 0; t < m; t++)
                        w->z[t] = -(double)AT(x, t, column) * AT(residual, t, (h - 1) * K + k);
                    int length = politis_white_circular_block_length(w->z, m, m);
                    if (length > 0) w->lengths[count++] = length;
                }
    return count ? block_length_median(w->lengths, count) : 1;
}

/* Steps 3 and 4 for one model: b_d into out (float), the settings into
   settings[0..3]. */
static void bootstrap_bias(int model, const CommonRowsDesign *design, const CommonRowsFit *data_fit, Rng *rng,
                           Work *w, float *out, int *settings) {
    const int m = design->n_rows, dim = common_rows_response_dim(model);
    Mat x = model_design(design, model);
    const int length = block_length(model, design, data_fit->beta[model], w);
    for (int i = 0; i < dim; i++) w->sum[i] = w->sum_squares[i] = 0;
    int n_draws = 0, n_redrawn = 0, rule_met = 0;
    while (n_draws < BOOTSTRAP_MAX && !rule_met) {
        for (int step = 0; step < BOOTSTRAP_STEP; step++) {
            int status;
            do {
                circular_block_bootstrap_rows(rng, m, length, w->rows);
                for (int i = 0; i < m; i++) w->counts[i] = 0;
                for (int i = 0; i < m; i++) w->counts[w->rows[i]]++;
                status = common_rows_weighted_least_squares(x, design->targets, w->counts, w->gram, w->cross, w->scale,
                                                            w->beta);
                if (status) n_redrawn++;
                assert(n_redrawn < 1000 && "common_rows_lp_benchmark_bias: a benchmark whose draws keep failing");
            } while (status);
            common_rows_responses(model, w->beta, data_fit->d, w->response);
            for (int i = 0; i < dim; i++) {
                double deviation = w->response[i] - data_fit->response[model][i];
                w->sum[i] += deviation;
                w->sum_squares[i] += deviation * deviation;
            }
        }
        n_draws += BOOTSTRAP_STEP;
        rule_met = 1;
        for (int i = 0; i < dim && rule_met; i++) {
            double bias = w->sum[i] / n_draws;
            double variance = (w->sum_squares[i] - n_draws * bias * bias) / (n_draws - 1);
            double standard_error = sqrt(fmax(variance, 0) / n_draws);
            rule_met = standard_error <= 0.1 * fabs(bias);
        }
    }
    for (int i = 0; i < dim; i++) out[i] = (float)(w->sum[i] / n_draws);
    settings[0] = length;
    settings[1] = n_draws;
    settings[2] = n_redrawn;
    settings[3] = rule_met;
}

static unsigned char *read_progress(const char *path, int n_samples) {
    unsigned char *done = calloc((size_t)n_samples, 1);
    assert(done);
    FILE *f = fopen(path, "r");
    if (!f) return done;
    int sample;
    while (fscanf(f, "%d", &sample) == 1)
        if (sample >= 0 && sample < n_samples) done[sample] = 1;
    fclose(f);
    return done;
}

int main(void) {
    openblas_set_num_threads(1);
    const int n_threads = omp_get_num_procs();
    int n_listed = 0;
    LpSample *samples = lp_list_samples(LP_FIT_DIR_DEFAULT, &n_listed);
    assert(n_listed > 0);
    const int n_samples = n_listed < SAMPLE_LIMIT ? n_listed : SAMPLE_LIMIT;
    const int n_replicates = lp_count_replicates(LP_INPUT_DIR_DEFAULT, samples[0].name);
    const int n_benchmark_runs = n_replicates - REFERENCE_RUNS;
    const int last_run = n_benchmark_runs < RUN_LIMIT ? n_benchmark_runs : RUN_LIMIT;

    BiasExpansionFile bias[COMMON_ROWS_N_MODELS], settings;
    for (int model = 0; model < COMMON_ROWS_N_MODELS; model++)
        bias[model] = bias_expansion_open(BIAS_EXPANSION_BENCHMARK_BIAS, model, n_samples, n_benchmark_runs,
                                          common_rows_response_dim(model), sizeof(float), 1);
    settings = bias_expansion_open(BIAS_EXPANSION_BOOTSTRAP_SETTINGS, 0, n_samples, n_benchmark_runs,
                                   COMMON_ROWS_N_MODELS * N_SETTINGS, sizeof(int), 1);
    char progress_path[640];
    snprintf(progress_path, sizeof progress_path, "%s/%s", BIAS_EXPANSION_DIR, PROGRESS_NAME);
    unsigned char *done = read_progress(progress_path, n_samples);
    int n_left = 0;
    for (int sample = 0; sample < n_samples; sample++) n_left += !done[sample];
    fprintf(stderr, "%d hardware threads, %d configurations, %d left, runs 0 to %d\n", n_threads, n_samples, n_left,
            last_run - 1);

    double started = omp_get_wtime();
    int n_finished = 0;
    Mat *stored = malloc((size_t)n_benchmark_runs * sizeof(Mat));
    assert(stored);
    for (int sample = 0; sample < n_samples; sample++) {
        if (done[sample]) continue;
        char dir[560];
        snprintf(dir, sizeof dir, "%s/%s", LP_INPUT_DIR_DEFAULT, samples[sample].name);
        for (int run = 0; run < n_benchmark_runs; run++) stored[run] = (Mat){0};
        for (int batch = 0; batch * ABM_SYSTEM_BATCH < last_run; batch++) {
            Mat block[ABM_SYSTEM_BATCH];
            int replicate[ABM_SYSTEM_BATCH];
            int count = abm_system_read_batch(dir, batch, block, replicate);
            for (int b = 0; b < count; b++) {
                if (replicate[b] < last_run) stored[replicate[b]] = block[b];
                else mat_free(block[b]);
            }
        }
        int n_rows = 0;
        for (int run = 0; run < last_run && !n_rows; run++)
            if (stored[run].d) n_rows = common_rows_n_rows(lp_system_n_periods(stored[run].c));
        assert(n_rows > 0 && "common_rows_lp_benchmark_bias: a configuration with no stored benchmark run");
        long n_failed = 0;
        #pragma omp parallel num_threads(n_threads) reduction(+:n_failed)
        {
            Work w = work_new(n_rows);
            CommonRowsFit *fit = malloc(sizeof(CommonRowsFit));
            assert(fit);
            #pragma omp for schedule(dynamic, 1)
            for (int run = 0; run < last_run; run++) {
                int *setting = (int *)settings.data + ((size_t)sample * n_benchmark_runs + run) * COMMON_ROWS_N_MODELS
                                                      * N_SETTINGS;
                float *out[COMMON_ROWS_N_MODELS];
                for (int model = 0; model < COMMON_ROWS_N_MODELS; model++) {
                    int dim = common_rows_response_dim(model);
                    out[model] = (float *)bias[model].data + ((size_t)sample * n_benchmark_runs + run) * dim;
                    for (int i = 0; i < dim; i++) out[model][i] = (float)NAN;
                    for (int i = 0; i < N_SETTINGS; i++) setting[model * N_SETTINGS + i] = 0;
                }
                if (!stored[run].d) {
                    n_failed++;
                    continue;
                }
                Mat y, switching, fz;
                double lambda;
                lp_system_from_stored(stored[run], &y, &switching);
                if (common_rows_weight(y, switching, &fz, &lambda)) {
                    CommonRowsDesign design = common_rows_design(y, fz);
                    assert(design.n_rows == n_rows && "common_rows_lp_benchmark_bias: runs of different lengths");
                    common_rows_fit_design(&design, 1, fit);
                    if (fit->status == 0)
                        for (int model = 0; model < COMMON_ROWS_N_MODELS; model++) {
                            Rng rng = rng_new(BOOTSTRAP_SEED, ((uint64_t)samples[sample].index * n_benchmark_runs + run)
                                                              * COMMON_ROWS_N_MODELS + model);
                            bootstrap_bias(model, &design, fit, &rng, &w, out[model], setting + model * N_SETTINGS);
                        }
                    else n_failed++;
                    common_rows_design_free(&design);
                    mat_free(fz);
                } else n_failed++;
                mat_free(switching);
                mat_free(y);
            }
            free(fit);
            work_free(&w);
        }
        for (int run = 0; run < n_benchmark_runs; run++) mat_free(stored[run]);
        for (int model = 0; model < COMMON_ROWS_N_MODELS; model++) bias_expansion_sync(&bias[model]);
        bias_expansion_sync(&settings);
        if (last_run == n_benchmark_runs) {
            FILE *progress = fopen(progress_path, "a");
            assert(progress && "common_rows_lp_benchmark_bias: cannot append to the progress file");
            fprintf(progress, "%d\n", sample);
            fclose(progress);
            done[sample] = 1;
        }
        n_finished++;
        double elapsed = omp_get_wtime() - started;
        fprintf(stderr, "%s done, %ld benchmarks without a fit, %.1f s per configuration, %.1f h left\n",
                samples[sample].name, n_failed, elapsed / n_finished, elapsed / n_finished * (n_left - n_finished) / 3600);
    }

    int all_done = 1;
    for (int sample = 0; sample < n_samples; sample++) all_done = all_done && done[sample];
    if (all_done) {
        for (int model = 0; model < COMMON_ROWS_N_MODELS; model++) bias_expansion_complete(&bias[model]);
        bias_expansion_complete(&settings);
        fprintf(stderr, "every configuration done, headers written\n");
    } else fprintf(stderr, "a partial run; the headers stay unwritten\n");
    for (int model = 0; model < COMMON_ROWS_N_MODELS; model++) bias_expansion_close(&bias[model]);
    bias_expansion_close(&settings);
    free(stored);
    free(done);
    lp_free_samples(samples, n_listed);
    return 0;
}
