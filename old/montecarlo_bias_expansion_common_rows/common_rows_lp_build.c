/*
Every run of every configuration fitted with the common-rows local projections
of montecarlo/common_rows_lp.h, linear and state-dependent (causal HP cycle at
the lambda estimated on the run's own switching series), and each
configuration's finite-sample bias of both response vectors estimated from its
reference runs, docs/bias_expansion_requirements.md, Section 5.

Reads the stored runs in out/dataset/abm_system/ (400 periods each, 397 fitted
periods, 379 rows) and refits them; the archives of
applications/abm_system_fit_lp.c are used only to list the configurations.

The bias of a configuration's responses is the least squares bias of
montecarlo/least_squares_bias.h, -H_hat^-1 C_hat, from its reference runs
(the last REFERENCE_RUNS = 100, runs 900 to 999, those with a response),
carried to the responses with d held fixed at the mean of those runs' d:
response (k, h, j) of state block s has bias
sum_m b_beta[first lag of m in s, equation (h, k)] d_bar[m][j] for h >= 1, and
0 at horizon 0, where the response is d itself.

Writes, under out/montecarlo/bias_expansion/ (montecarlo/bias_expansion_files.h):

  response_cache/lp_lin_common_rows.f32 and
  response_cache/lp_nl_causal_hp_estimated_lambda_common_rows.f32
  simulation_bias_lin.f64 and simulation_bias_nl.f64
  common_rows_lp_build_report.txt   failures, the share of lambda estimates at
                                    the bound, and per model the quantiles over
                                    configurations of the ratio of the mean
                                    squared bias to the mean response variance
                                    of the reference runs

Skips everything when all four arrays exist with the expected headers; --refit
fits again. Every hardware thread, one configuration per thread at a time.
*/

#include "montecarlo/bias_expansion_files.h"
#include "montecarlo/least_squares_bias.h"
#include <et_al./stats.h>
#include <cblas.h>

static int compare_double(const void *a, const void *b) {
    double x = *(const double *)a, y = *(const double *)b;
    return (x > y) - (x < y);
}

static double quantile_of(double *values, int n, double probability) {
    qsort(values, (size_t)n, sizeof(double), compare_double);
    double position = probability * (n - 1);
    int below = (int)floor(position);
    int above = below + 1 < n ? below + 1 : below;
    return values[below] + (position - below) * (values[above] - values[below]);
}

int main(int argc, char **argv) {
    int force_refit = argc > 1 && strcmp(argv[1], "--refit") == 0;
    assert((argc == 1 || force_refit) && argc <= 2 && "common_rows_lp_build: the only flag is --refit");
    openblas_set_num_threads(1);
    const int n_threads = omp_get_num_procs();

    int n_samples = 0;
    LpSample *samples = lp_list_samples(LP_FIT_DIR_DEFAULT, &n_samples);
    assert(n_samples > 0 && "common_rows_lp_build: no configurations listed");
    const int n_listed = n_samples;
#ifdef SAMPLE_LIMIT
    if (n_samples > SAMPLE_LIMIT) n_samples = SAMPLE_LIMIT;
#endif
    const int n_replicates = lp_count_replicates(LP_INPUT_DIR_DEFAULT, samples[0].name);
    const int first_reference = n_replicates - REFERENCE_RUNS;
    assert(first_reference >= 2 && "common_rows_lp_build: too few runs for the split");

    BiasExpansionFile cache[COMMON_ROWS_N_MODELS], bias[COMMON_ROWS_N_MODELS];
    int present = !force_refit;
    for (int model = 0; model < COMMON_ROWS_N_MODELS && present; model++) {
        BiasExpansionFile c = bias_expansion_open(BIAS_EXPANSION_CACHE, model, n_samples, n_replicates,
                                                  common_rows_response_dim(model), sizeof(float), 0);
        BiasExpansionFile b = bias_expansion_open(BIAS_EXPANSION_SIMULATION_BIAS, model, n_samples, REFERENCE_RUNS,
                                                  common_rows_response_dim(model), sizeof(double), 0);
        present = c.mapping && b.mapping;
        bias_expansion_close(&c);
        bias_expansion_close(&b);
    }
    if (present) {
        fprintf(stderr, "every array is in %s; --refit fits again\n", BIAS_EXPANSION_DIR);
        lp_free_samples(samples, n_listed);
        return 0;
    }
    for (int model = 0; model < COMMON_ROWS_N_MODELS; model++) {
        cache[model] = bias_expansion_open(BIAS_EXPANSION_CACHE, model, n_samples, n_replicates,
                                           common_rows_response_dim(model), sizeof(float), 1);
        bias[model] = bias_expansion_open(BIAS_EXPANSION_SIMULATION_BIAS, model, n_samples, REFERENCE_RUNS,
                                          common_rows_response_dim(model), sizeof(double), 1);
        /* A refit over finished files clears their headers first, so an
           interrupted refit does not leave them reading as finished. */
        memset(cache[model].mapping, 0, sizeof cache[model].header);
        memset(bias[model].mapping, 0, sizeof bias[model].header);
        bias_expansion_sync(&cache[model]);
        bias_expansion_sync(&bias[model]);
    }

    const int n_regressors[COMMON_ROWS_N_MODELS] = { common_rows_n_regressors(COMMON_ROWS_LIN),
                                                     common_rows_n_regressors(COMMON_ROWS_NL) };
    const int q = COMMON_ROWS_N_TARGETS, K = COMMON_ROWS_K;
    long n_failed = 0, n_lambda_at_bound = 0, n_fitted = 0;
    /* Per configuration and model: mean squared bias over the entries, mean
       variance of the reference runs' responses over the entries, reference
       runs used. */
    double *mean_squared_bias = calloc((size_t)COMMON_ROWS_N_MODELS * n_samples, sizeof(double));
    double *mean_variance = calloc((size_t)COMMON_ROWS_N_MODELS * n_samples, sizeof(double));
    int *n_reference_used = calloc((size_t)n_samples, sizeof(int));
    assert(mean_squared_bias && mean_variance && n_reference_used);
    double started = omp_get_wtime();
    int n_done = 0, stored_periods = 0;

    #pragma omp parallel num_threads(n_threads) reduction(+:n_failed, n_lambda_at_bound, n_fitted)
    {
        CommonRowsFit *fit = malloc(sizeof(CommonRowsFit));
        mreal *gram_reference[COMMON_ROWS_N_MODELS], *beta_reference[COMMON_ROWS_N_MODELS];
        double *response_reference[COMMON_ROWS_N_MODELS], *coefficient_bias[COMMON_ROWS_N_MODELS];
        for (int model = 0; model < COMMON_ROWS_N_MODELS; model++) {
            int n = n_regressors[model];
            gram_reference[model] = malloc((size_t)REFERENCE_RUNS * n * n * sizeof(mreal));
            beta_reference[model] = malloc((size_t)REFERENCE_RUNS * n * q * sizeof(mreal));
            response_reference[model] = malloc((size_t)REFERENCE_RUNS * common_rows_response_dim(model) * sizeof(double));
            coefficient_bias[model] = malloc((size_t)n * q * sizeof(double));
            assert(gram_reference[model] && beta_reference[model] && response_reference[model]
                   && coefficient_bias[model]);
        }
        mreal *d_reference = malloc((size_t)REFERENCE_RUNS * K * K * sizeof(mreal));
        assert(fit && d_reference);

        #pragma omp for schedule(dynamic)
        for (int sample = 0; sample < n_samples; sample++) {
            char dir[560];
            snprintf(dir, sizeof dir, "%s/%s", LP_INPUT_DIR_DEFAULT, samples[sample].name);
            for (int model = 0; model < COMMON_ROWS_N_MODELS; model++)
                for (int replicate = 0; replicate < n_replicates; replicate++)
                    ((float *)cache[model].data)[((size_t)sample * n_replicates + replicate)
                                                 * common_rows_response_dim(model)] = (float)NAN;
            int n_reference = 0;
            int n_batches = (n_replicates + ABM_SYSTEM_BATCH - 1) / ABM_SYSTEM_BATCH;
            for (int batch = 0; batch < n_batches; batch++) {
                Mat block[ABM_SYSTEM_BATCH];
                int replicate[ABM_SYSTEM_BATCH];
                int count = abm_system_read_batch(dir, batch, block, replicate);
                for (int b = 0; b < count; b++) {
                    int run = replicate[b];
                    if (run >= n_replicates) {
                        mat_free(block[b]);
                        continue;
                    }
                    double lambda = NAN;
                    #pragma omp atomic write
                    stored_periods = block[b].c;
                    int status = common_rows_fit_stored(block[b], fit, &lambda);
                    mat_free(block[b]);
                    HpEstimateOptions options = hp_estimate_default_options();
                    if (!MISNAN(lambda) && fabs(log(1 / lambda) - options.log_q_lower) < 1e-3) n_lambda_at_bound++;
                    else if (!MISNAN(lambda) && fabs(options.log_q_upper - log(1 / lambda)) < 1e-3) n_lambda_at_bound++;
                    n_fitted++;
                    int finite = status == 0;
                    for (int model = 0; model < COMMON_ROWS_N_MODELS && finite; model++)
                        for (int i = 0; i < common_rows_response_dim(model) && finite; i++)
                            finite = !MISNAN(fit->response[model][i]) && !MISINF(fit->response[model][i]);
                    if (!finite) {
                        n_failed++;
                        continue;
                    }
                    for (int model = 0; model < COMMON_ROWS_N_MODELS; model++) {
                        int dim = common_rows_response_dim(model);
                        float *slot = (float *)cache[model].data + ((size_t)sample * n_replicates + run) * dim;
                        for (int i = 0; i < dim; i++) slot[i] = (float)fit->response[model][i];
                    }
                    if (run >= first_reference) {
                        for (int model = 0; model < COMMON_ROWS_N_MODELS; model++) {
                            int n = n_regressors[model], dim = common_rows_response_dim(model);
                            memcpy(gram_reference[model] + (size_t)n_reference * n * n, fit->gram[model],
                                   (size_t)n * n * sizeof(mreal));
                            memcpy(beta_reference[model] + (size_t)n_reference * n * q, fit->beta[model],
                                   (size_t)n * q * sizeof(mreal));
                            memcpy(response_reference[model] + (size_t)n_reference * dim, fit->response[model],
                                   (size_t)dim * sizeof(double));
                        }
                        memcpy(d_reference + (size_t)n_reference * K * K, fit->d, (size_t)K * K * sizeof(mreal));
                        n_reference++;
                    }
                }
            }

            double d_bar[COMMON_ROWS_K * COMMON_ROWS_K] = { 0 };
            for (int r = 0; r < n_reference; r++)
                for (int i = 0; i < K * K; i++) d_bar[i] += d_reference[(size_t)r * K * K + i] / n_reference;
            n_reference_used[sample] = n_reference;
            for (int model = 0; model < COMMON_ROWS_N_MODELS; model++) {
                int n = n_regressors[model], dim = common_rows_response_dim(model);
                double *out = (double *)bias[model].data + (size_t)sample * dim;
                int status = n_reference >= 2
                    ? least_squares_bias(gram_reference[model], beta_reference[model], n_reference, n, q,
                                         coefficient_bias[model])
                    : -1;
                for (int i = 0; i < dim; i++) out[i] = NAN;
                if (status) continue;
                for (int s = 0; s < common_rows_n_states(model); s++)
                    for (int k = 0; k < K; k++)
                        for (int j = 0; j < K; j++) {
                            out[common_rows_response_index(s, k, 0, j)] = 0;
                            for (int h = 1; h <= COMMON_ROWS_HOR; h++) {
                                double sum = 0;
                                for (int m = 0; m < K; m++)
                                    sum += coefficient_bias[model][common_rows_first_lag_column(s, m) * q
                                                                   + (h - 1) * K + k] * d_bar[m * K + j];
                                out[common_rows_response_index(s, k, h, j)] = sum;
                            }
                        }
                double squared = 0, variance = 0;
                for (int i = 0; i < dim; i++) {
                    double mean = 0, second = 0;
                    for (int r = 0; r < n_reference; r++) mean += response_reference[model][(size_t)r * dim + i];
                    mean /= n_reference;
                    for (int r = 0; r < n_reference; r++) {
                        double deviation = response_reference[model][(size_t)r * dim + i] - mean;
                        second += deviation * deviation;
                    }
                    variance += second / (n_reference - 1);
                    squared += out[i] * out[i];
                }
                mean_squared_bias[(size_t)model * n_samples + sample] = squared / dim;
                mean_variance[(size_t)model * n_samples + sample] = variance / dim;
            }

            #pragma omp critical
            {
                n_done++;
                if (n_done % 50 == 0)
                    fprintf(stderr, "%d of %d configurations, %.0f s\n", n_done, n_samples, omp_get_wtime() - started);
            }
        }

        for (int model = 0; model < COMMON_ROWS_N_MODELS; model++) {
            free(gram_reference[model]);
            free(beta_reference[model]);
            free(response_reference[model]);
            free(coefficient_bias[model]);
        }
        free(d_reference);
        free(fit);
    }
    double elapsed = omp_get_wtime() - started;

    for (int model = 0; model < COMMON_ROWS_N_MODELS; model++) {
        bias_expansion_complete(&cache[model]);
        bias_expansion_complete(&bias[model]);
    }

    char report_path[640];
    snprintf(report_path, sizeof report_path, "%s/common_rows_lp_build_report.txt", BIAS_EXPANSION_DIR);
    FILE *report = fopen(report_path, "w");
    assert(report && "common_rows_lp_build: cannot write the report");
    fprintf(report, "Common-rows local projections of montecarlo/common_rows_lp.h on every stored run, and each\n"
                    "configuration's simulation bias from its reference runs (runs %d to %d).\n\n",
            first_reference, n_replicates - 1);
    fprintf(report, "configurations %d, runs per configuration %d, stored periods per run %d, rows per run %d\n",
            n_samples, n_replicates, stored_periods, common_rows_n_rows(lp_system_n_periods(stored_periods)));
    fprintf(report, "runs fitted %ld, runs without a finite response %ld\n", n_fitted, n_failed);
    fprintf(report, "lambda estimates within 1e-3 of either end of log q in [-20, 10]: %ld\n", n_lambda_at_bound);
    int fewest = REFERENCE_RUNS;
    for (int sample = 0; sample < n_samples; sample++)
        if (n_reference_used[sample] < fewest) fewest = n_reference_used[sample];
    fprintf(report, "fewest reference runs with a response in one configuration: %d of %d\n", fewest, REFERENCE_RUNS);
    fprintf(report, "wall time %.0f s on %d threads\n\n", elapsed, n_threads);
    fprintf(report, "Per configuration, ratio of the mean over the entries of the squared estimated bias to the\n"
                    "mean over the entries of the response variance across its reference runs (divisor M - 1).\n"
                    "Quantiles over configurations:\n\n");
    double *ratio = malloc((size_t)n_samples * sizeof(double));
    assert(ratio);
    for (int model = 0; model < COMMON_ROWS_N_MODELS; model++) {
        int n = 0;
        for (int sample = 0; sample < n_samples; sample++) {
            double v = mean_variance[(size_t)model * n_samples + sample];
            double b = mean_squared_bias[(size_t)model * n_samples + sample];
            if (v > 0 && !MISNAN(b)) ratio[n++] = b / v;
        }
        fprintf(report, "%s: %d configurations, 5%% %.4f, 25%% %.4f, median %.4f, 75%% %.4f, 95%% %.4f\n",
                bias_expansion_model_label[model], n, quantile_of(ratio, n, 0.05), quantile_of(ratio, n, 0.25),
                quantile_of(ratio, n, 0.5), quantile_of(ratio, n, 0.75), quantile_of(ratio, n, 0.95));
    }
    fclose(report);
    fprintf(stderr, "wrote %s\n", report_path);

    free(ratio);
    for (int model = 0; model < COMMON_ROWS_N_MODELS; model++) {
        bias_expansion_close(&cache[model]);
        bias_expansion_close(&bias[model]);
    }
    free(n_reference_used);
    free(mean_variance);
    free(mean_squared_bias);
    lp_free_samples(samples, n_listed);
    return 0;
}
