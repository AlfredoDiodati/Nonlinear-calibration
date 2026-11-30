/*
The finite-sample bias of every benchmark run's own response vectors, b_d, by
the circular block bootstrap of its series with the control variate of
docs/bias_expansion_requirements.md, Section 6, (6.1) and (6.2), as it would be
computed on the US data: from that one series and nothing else.

Benchmarks: runs 0 .. n - REFERENCE_RUNS - 1 of every configuration (0 to 899),
under the linear projection and both states of the state-dependent projection
under the causal HP cycle at the estimated lambda, on the rows of
montecarlo/bias_expansion_files.h's setting. Each benchmark is fitted
(bias_expansion_fit) and its b_d computed by et_al's lp_lin_bootstrap_bias and
lp_nl_bootstrap_bias with d and the state weight of that fit: the block length
from the Politis-White rule, a draw per horizon or one for all horizons as the
rows say, and draws from 500 in steps of 500 until every entry's Monte Carlo
standard error is at most 0.01 times its standard deviation over the draws, at
most 100,000 (lp_bootstrap_default_options; et_al's
docs/LP_BIAS_DOCUMENTATION.md).

Seeds: rng_new(BOOTSTRAP_SEED, (cop number * benchmark runs + run) * 2 + model),
BOOTSTRAP_SEED 20261128. A benchmark's estimate depends on its series and its
seed only, so it is the same whichever machine computes it.

Machines: et_al's cluster/cluster.h. This machine reads the series, sends each
benchmark's series and seed stream as one task, and computes ranges of tasks
itself; any machine running this same binary as a worker or deploy daemon
(--cluster-worker, --cluster-daemon) computes the others. CLUSTER_ADDRS, a
space-separated list of "ip" or "ip:port", names the machines; without it they
are found by broadcast; "none" keeps the job on this machine. With no other
machine the whole job runs here.
CONFIGURATIONS_PER_MAP configurations go out as one job, so the wait for the
last range of a job is paid once per that many configurations.

Writes benchmark_bias_lin.f32, benchmark_bias_nl.f32 and
benchmark_bootstrap_settings.i32 under the setting's directory. Resumable by
configuration: a configuration is listed in benchmark_bias_progress.txt once
its rows are written back, and a rerun skips the ones listed. The headers are
written when every configuration is done. On every machine, every hardware
thread, the benchmarks of one range side by side. SAMPLE_LIMIT and RUN_LIMIT
restrict a test build.
*/

#define _DEFAULT_SOURCE
#include "montecarlo/bias_expansion_files.h"
#include <et_al./cluster/cluster.h>
#include <cblas.h>

#ifndef BOOTSTRAP_SEED
#define BOOTSTRAP_SEED 20261128
#endif
#ifndef SAMPLE_LIMIT
#define SAMPLE_LIMIT 1000000
#endif
#ifndef RUN_LIMIT
#define RUN_LIMIT 1000000
#endif
#ifndef CONFIGURATIONS_PER_MAP
#define CONFIGURATIONS_PER_MAP 8
#endif
#ifndef TASKS_PER_RANGE
#define TASKS_PER_RANGE 64
#endif
#define N_SETTINGS 4
#define PROGRESS_NAME "benchmark_bias_progress.txt"

/* A task's input column: the seed stream, the number of periods (0 for a run
   that could not be read), then the series, K x periods in row-major order,
   padded to the longest series of the job. Its output column: the linear b_d,
   both states' b_d, each model's N_SETTINGS settings, the number of models
   without an estimate. */
#define INPUT_STREAM_ROW 0
#define INPUT_PERIODS_ROW 1
#define INPUT_SERIES_ROW 2
#define OUTPUT_LIN_ROW 0
#define OUTPUT_NL_ROW LP_SYSTEM_RESPONSE_DIM
#define OUTPUT_SETTINGS_ROW (3 * LP_SYSTEM_RESPONSE_DIM)
#define OUTPUT_FAILED_ROW (OUTPUT_SETTINGS_ROW + BIAS_N_MODELS * N_SETTINGS)
#define OUTPUT_ROWS (OUTPUT_FAILED_ROW + 1)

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

/* One benchmark's b_d of both models into out[model] (float), the settings
   into setting[model * N_SETTINGS ..]: block length, draws, draws redrawn,
   rule met. Returns the number of models without an estimate. */
static int benchmark_bias(Mat stored, uint64_t stream, float **out, int *setting) {
    Mat y, switching;
    LpNlSpec spec;
    LpLinNlFit fit = {0};
    if (!bias_expansion_fit(stored, &y, &switching, &spec, &fit)) return BIAS_N_MODELS;
    const LpBootstrapOptions options = lp_bootstrap_default_options();
    int n_failed = 0;
    for (int model = 0; model < BIAS_N_MODELS; model++) {
        Rng rng = rng_new(BOOTSTRAP_SEED, stream * BIAS_N_MODELS + model);
        int *s = setting + model * N_SETTINGS;
        if (model == BIAS_LIN) {
            LpLinBootstrapBias b = lp_lin_bootstrap_bias(y, spec.lin, fit.lin.d, &rng, options);
            if (b.status == 0) {
                for (int i = 0; i < LP_SYSTEM_RESPONSE_DIM; i++) out[model][i] = (float)b.irf_lin_bias.d[i];
                s[0] = b.l, s[1] = b.B, s[2] = b.redrawn, s[3] = b.rule_met;
            } else n_failed++;
            lp_lin_bootstrap_bias_free(&b);
        } else {
            LpNlBootstrapBias b = lp_nl_bootstrap_bias(y, fit.nl.fz, spec, fit.nl.d, &rng, options);
            if (b.status == 0) {
                for (int i = 0; i < LP_SYSTEM_RESPONSE_DIM; i++) {
                    out[model][i] = (float)b.irf_s1_bias.d[i];
                    out[model][LP_SYSTEM_RESPONSE_DIM + i] = (float)b.irf_s2_bias.d[i];
                }
                s[0] = b.l, s[1] = b.B, s[2] = b.redrawn, s[3] = b.rule_met;
            } else n_failed++;
            lp_nl_bootstrap_bias_free(&b);
        }
    }
    lp_lin_nl_fit_free(&fit);
    mat_free(switching);
    mat_free(y);
    return n_failed;
}

/* The task every machine runs on a range of benchmarks. The estimates pass
   through float before they are stored as mreal, so the coordinator writes
   exactly the floats a single-machine run writes. */
static void benchmark_bias_range(ClusterChunk *chunk) {
    const int n_tasks = chunk->inputs.c;
    #pragma omp parallel for schedule(dynamic, 1) num_threads(omp_get_num_procs())
    for (int j = 0; j < n_tasks; j++) {
        float lin[LP_SYSTEM_RESPONSE_DIM], nl[2 * LP_SYSTEM_RESPONSE_DIM];
        int setting[BIAS_N_MODELS * N_SETTINGS] = {0};
        for (int i = 0; i < LP_SYSTEM_RESPONSE_DIM; i++) lin[i] = (float)NAN;
        for (int i = 0; i < 2 * LP_SYSTEM_RESPONSE_DIM; i++) nl[i] = (float)NAN;
        float *out[BIAS_N_MODELS] = { lin, nl };
        const int periods = (int)AT(chunk->inputs, INPUT_PERIODS_ROW, j);
        int n_failed = BIAS_N_MODELS;
        if (periods > 0) {
            Mat stored = mat_new(LP_SYSTEM_K, periods);
            for (int k = 0; k < LP_SYSTEM_K; k++)
                for (int t = 0; t < periods; t++)
                    AT(stored, k, t) = AT(chunk->inputs, INPUT_SERIES_ROW + k * periods + t, j);
            n_failed = benchmark_bias(stored, (uint64_t)AT(chunk->inputs, INPUT_STREAM_ROW, j), out, setting);
            mat_free(stored);
        }
        for (int i = 0; i < LP_SYSTEM_RESPONSE_DIM; i++) AT(chunk->results, OUTPUT_LIN_ROW + i, j) = lin[i];
        for (int i = 0; i < 2 * LP_SYSTEM_RESPONSE_DIM; i++) AT(chunk->results, OUTPUT_NL_ROW + i, j) = nl[i];
        for (int i = 0; i < BIAS_N_MODELS * N_SETTINGS; i++)
            AT(chunk->results, OUTPUT_SETTINGS_ROW + i, j) = setting[i];
        AT(chunk->results, OUTPUT_FAILED_ROW, j) = n_failed;
    }
}

/* The machines in CLUSTER_ADDRS, or those that answer a broadcast; this
machine alone when CLUSTER_ADDRS is "none". */
static Cluster open_machines(void) {
    ClusterOptions options = cluster_options_default();
    options.chunk = TASKS_PER_RANGE;
    const char *listed = getenv("CLUSTER_ADDRS");
    if (listed && strcmp(listed, "none") == 0) return cluster_open_addrs(options, NULL, 0);
    if (!listed || !*listed) return cluster_open_opts(options);
    char buffer[1024];
    snprintf(buffer, sizeof buffer, "%s", listed);
    const char *addrs[CLUSTER_MAX_PEERS];
    int n_addrs = 0;
    for (char *token = strtok(buffer, " "); token && n_addrs < CLUSTER_MAX_PEERS; token = strtok(NULL, " "))
        addrs[n_addrs++] = token;
    return cluster_open_addrs(options, addrs, n_addrs);
}

int main(int argc, char **argv) {
    openblas_set_num_threads(1);
    cluster_init(argc, argv, benchmark_bias_range, NULL);

    int n_listed = 0;
    LpSample *samples = lp_list_samples(LP_FIT_DIR_DEFAULT, &n_listed);
    assert(n_listed > 0);
    const int n_samples = n_listed < SAMPLE_LIMIT ? n_listed : SAMPLE_LIMIT;
    const int n_replicates = lp_count_replicates(LP_INPUT_DIR_DEFAULT, samples[0].name);
    const int n_benchmark_runs = n_replicates - REFERENCE_RUNS;
    const int last_run = n_benchmark_runs < RUN_LIMIT ? n_benchmark_runs : RUN_LIMIT;

    BiasExpansionFile bias[BIAS_N_MODELS], settings;
    for (int model = 0; model < BIAS_N_MODELS; model++)
        bias[model] = bias_expansion_open(BIAS_EXPANSION_BENCHMARK_BIAS, model, n_listed, n_benchmark_runs,
                                          bias_expansion_dim(model), sizeof(float), 1);
    settings = bias_expansion_open(BIAS_EXPANSION_BOOTSTRAP_SETTINGS, 0, n_listed, n_benchmark_runs,
                                   BIAS_N_MODELS * N_SETTINGS, sizeof(int), 1);
    char progress_path[640];
    snprintf(progress_path, sizeof progress_path, "%s/%s", BIAS_EXPANSION_DIR, PROGRESS_NAME);
    unsigned char *done = read_progress(progress_path, n_listed);
    int *pending = malloc((size_t)n_samples * sizeof(int));
    assert(pending);
    int n_left = 0;
    for (int sample = 0; sample < n_samples; sample++)
        if (!done[sample]) pending[n_left++] = sample;

    Cluster machines = open_machines();
    fprintf(stderr, "%d machines (%d here), rows %s, %d configurations, %d left, runs 0 to %d\n",
            cluster_size(&machines), omp_get_num_procs(),
            BIAS_EXPANSION_ROWS == LP_ROWS_COMMON ? "common" : "per horizon", n_samples, n_left, last_run - 1);

    double started = omp_get_wtime();
    int n_finished = 0;
    Mat *stored = malloc((size_t)CONFIGURATIONS_PER_MAP * last_run * sizeof(Mat));
    assert(stored);
    for (int first = 0; first < n_left; first += CONFIGURATIONS_PER_MAP) {
        const int n_in_map = n_left - first < CONFIGURATIONS_PER_MAP ? n_left - first : CONFIGURATIONS_PER_MAP;
        const int n_tasks = n_in_map * last_run;
        int max_periods = 0;
        for (int c = 0; c < n_in_map; c++) {
            char dir[560];
            snprintf(dir, sizeof dir, "%s/%s", LP_INPUT_DIR_DEFAULT, samples[pending[first + c]].name);
            for (int run = 0; run < last_run; run++) stored[c * last_run + run] = (Mat){0};
            for (int batch = 0; batch * ABM_SYSTEM_BATCH < last_run; batch++) {
                Mat block[ABM_SYSTEM_BATCH];
                int replicate[ABM_SYSTEM_BATCH];
                int count = abm_system_read_batch(dir, batch, block, replicate);
                for (int b = 0; b < count; b++) {
                    if (replicate[b] < last_run) {
                        assert(block[b].r == LP_SYSTEM_K);
                        stored[c * last_run + replicate[b]] = block[b];
                        if (block[b].c > max_periods) max_periods = block[b].c;
                    } else mat_free(block[b]);
                }
            }
        }
        Mat inputs = mat_new(INPUT_SERIES_ROW + LP_SYSTEM_K * max_periods, n_tasks);
        for (int i = 0; i < inputs.r * inputs.c; i++) inputs.d[i] = 0;
        for (int c = 0; c < n_in_map; c++)
            for (int run = 0; run < last_run; run++) {
                const int task = c * last_run + run;
                const Mat series = stored[task];
                AT(inputs, INPUT_STREAM_ROW, task) = (mreal)((uint64_t)samples[pending[first + c]].index * n_benchmark_runs + run);
                AT(inputs, INPUT_PERIODS_ROW, task) = series.d ? series.c : 0;
                for (int k = 0; series.d && k < LP_SYSTEM_K; k++)
                    for (int t = 0; t < series.c; t++)
                        AT(inputs, INPUT_SERIES_ROW + k * series.c + t, task) = AT(series, k, t);
                mat_free(stored[task]);
            }

        Mat results = cluster_map(&machines, inputs, CLUSTER_NO_SHARED, OUTPUT_ROWS);
        mat_free(inputs);

        for (int c = 0; c < n_in_map; c++) {
            const int sample = pending[first + c];
            long n_failed = 0;
            for (int run = 0; run < last_run; run++) {
                const int task = c * last_run + run;
                const size_t row = (size_t)sample * n_benchmark_runs + run;
                float *lin = (float *)bias[BIAS_LIN].data + row * bias_expansion_dim(BIAS_LIN);
                float *nl = (float *)bias[BIAS_NL].data + row * bias_expansion_dim(BIAS_NL);
                int *setting = (int *)settings.data + row * BIAS_N_MODELS * N_SETTINGS;
                for (int i = 0; i < LP_SYSTEM_RESPONSE_DIM; i++) lin[i] = (float)AT(results, OUTPUT_LIN_ROW + i, task);
                for (int i = 0; i < 2 * LP_SYSTEM_RESPONSE_DIM; i++) nl[i] = (float)AT(results, OUTPUT_NL_ROW + i, task);
                for (int i = 0; i < BIAS_N_MODELS * N_SETTINGS; i++)
                    setting[i] = (int)AT(results, OUTPUT_SETTINGS_ROW + i, task);
                n_failed += (long)AT(results, OUTPUT_FAILED_ROW, task);
            }
            fprintf(stderr, "%s done, %ld estimates missing\n", samples[sample].name, n_failed);
        }
        mat_free(results);
        for (int model = 0; model < BIAS_N_MODELS; model++) bias_expansion_sync(&bias[model]);
        bias_expansion_sync(&settings);
        if (last_run == n_benchmark_runs) {
            FILE *progress = fopen(progress_path, "a");
            assert(progress && "lp_benchmark_bias: cannot append to the progress file");
            for (int c = 0; c < n_in_map; c++) {
                fprintf(progress, "%d\n", pending[first + c]);
                done[pending[first + c]] = 1;
            }
            fclose(progress);
        }
        n_finished += n_in_map;
        double elapsed = omp_get_wtime() - started;
        fprintf(stderr, "%d of %d configurations done, %.1f s per configuration, %.1f h left\n", n_finished, n_left,
                elapsed / n_finished, elapsed / n_finished * (n_left - n_finished) / 3600);
    }
    cluster_close(&machines);

    int all_done = 1;
    for (int sample = 0; sample < n_listed; sample++) all_done = all_done && done[sample];
    if (all_done) {
        for (int model = 0; model < BIAS_N_MODELS; model++) bias_expansion_complete(&bias[model]);
        bias_expansion_complete(&settings);
        fprintf(stderr, "every configuration done, headers written\n");
    } else fprintf(stderr, "a partial run; the headers stay unwritten\n");
    for (int model = 0; model < BIAS_N_MODELS; model++) bias_expansion_close(&bias[model]);
    bias_expansion_close(&settings);
    free(stored);
    free(pending);
    free(done);
    lp_free_samples(samples, n_listed);
    return 0;
}
