/*
Each configuration's finite-sample bias of the response vectors of the linear
projection and of both states of the state-dependent projection under the
causal HP cycle at the estimated lambda, docs/bias_expansion_requirements.md,
Section 5, from its reference runs (the last REFERENCE_RUNS = 100, runs 900 to
999), on the rows of montecarlo/bias_expansion_files.h's setting.

Every reference run is fitted again (bias_expansion_fit) and its regressions of
every horizon taken in full, every coefficient and x'x / T_h, by et_al's
lp_lin_regressions and lp_nl_regressions; et_al's lp_lin_simulation_bias and
lp_nl_simulation_bias turn the 100 into the bias of every response, with d held
at the mean of their d and 0 at horizon 0 (et_al's docs/LP_BIAS_DOCUMENTATION.md).

As a check, every reference run's fitted responses are compared with the ones
the grid reads (bias_expansion_response_cache, float32): the largest gap
relative to the largest response of its (state, variable, shock) triple goes to
the report.

Writes simulation_bias_lin.f64 and simulation_bias_nl.f64 under the setting's
directory and lp_simulation_bias_report.txt beside them: runs refitted and
failed, the largest gap to the cached responses, and per model the quantiles
over configurations of the mean squared bias over the entries divided by the
mean response variance of the reference runs. Skips when both arrays exist;
--refit computes them again. Every hardware thread, one configuration per
thread at a time. SAMPLE_LIMIT restricts a test build to the first
configurations.
*/

#include "montecarlo/bias_expansion_files.h"
#include <cblas.h>

#ifndef SAMPLE_LIMIT
#define SAMPLE_LIMIT 1000000
#endif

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

/* The largest gap between fitted and cached responses, each relative to the
   largest cached response of its (state, variable, shock) triple. */
static double cache_gap(int model, const double *fitted, const float *cached) {
    const int K = LP_SYSTEM_K, hor = LP_SYSTEM_HOR;
    double worst = 0;
    for (int s = 0; s < (model == BIAS_LIN ? 1 : 2); s++)
        for (int k = 0; k < K; k++)
            for (int j = 0; j < K; j++) {
                double scale = 0, gap = 0;
                for (int h = 0; h <= hor; h++) {
                    int at = s * LP_SYSTEM_RESPONSE_DIM + (k * (hor + 1) + h) * K + j;
                    scale = fmax(scale, fabs((double)cached[at]));
                    gap = fmax(gap, fabs(fitted[at] - (double)cached[at]));
                }
                if (scale > 0) worst = fmax(worst, gap / scale);
            }
    return worst;
}

int main(int argc, char **argv) {
    int force_refit = argc > 1 && strcmp(argv[1], "--refit") == 0;
    assert((argc == 1 || force_refit) && argc <= 2 && "lp_simulation_bias: the only flag is --refit");
    openblas_set_num_threads(1);
    const int n_threads = omp_get_num_procs();
    int n_listed = 0;
    LpSample *samples = lp_list_samples(LP_FIT_DIR_DEFAULT, &n_listed);
    assert(n_listed > 0 && "lp_simulation_bias: no configurations listed");
    const int n_samples = n_listed < SAMPLE_LIMIT ? n_listed : SAMPLE_LIMIT;
    const int n_replicates = lp_count_replicates(LP_INPUT_DIR_DEFAULT, samples[0].name);
    const int first_reference = n_replicates - REFERENCE_RUNS;

    int present = !force_refit;
    for (int model = 0; model < BIAS_N_MODELS && present; model++) {
        BiasExpansionFile b = bias_expansion_open(BIAS_EXPANSION_SIMULATION_BIAS, model, n_listed, REFERENCE_RUNS,
                                                  bias_expansion_dim(model), sizeof(double), 0);
        present = b.mapping != NULL;
        bias_expansion_close(&b);
    }
    if (present) {
        fprintf(stderr, "both simulation bias arrays are in %s; --refit computes them again\n", BIAS_EXPANSION_DIR);
        lp_free_samples(samples, n_listed);
        return 0;
    }
    BiasExpansionFile bias[BIAS_N_MODELS];
    ResponseCache cache[BIAS_N_MODELS];
    for (int model = 0; model < BIAS_N_MODELS; model++) {
        bias[model] = bias_expansion_open(BIAS_EXPANSION_SIMULATION_BIAS, model, n_listed, REFERENCE_RUNS,
                                          bias_expansion_dim(model), sizeof(double), 1);
        memset(bias[model].mapping, 0, sizeof bias[model].header);
        bias_expansion_sync(&bias[model]);
        cache[model] = bias_expansion_response_cache(model, samples, n_listed, n_replicates);
    }

    long n_fitted = 0, n_failed = 0;
    double worst_gap = 0;
    double *mean_squared_bias = calloc((size_t)BIAS_N_MODELS * n_samples, sizeof(double));
    double *mean_variance = calloc((size_t)BIAS_N_MODELS * n_samples, sizeof(double));
    int *n_used = calloc((size_t)n_samples, sizeof(int)), *bias_status = calloc((size_t)BIAS_N_MODELS * n_samples, sizeof(int));
    assert(mean_squared_bias && mean_variance && n_used && bias_status);
    double started = omp_get_wtime();
    int n_done = 0;

    #pragma omp parallel num_threads(n_threads) reduction(+:n_fitted, n_failed) reduction(max:worst_gap)
    {
        LpRegressions *regressions[BIAS_N_MODELS];
        double *responses[BIAS_N_MODELS];
        for (int model = 0; model < BIAS_N_MODELS; model++) {
            regressions[model] = malloc((size_t)REFERENCE_RUNS * sizeof(LpRegressions));
            responses[model] = malloc((size_t)REFERENCE_RUNS * bias_expansion_dim(model) * sizeof(double));
            assert(regressions[model] && responses[model]);
        }
        #pragma omp for schedule(dynamic)
        for (int sample = 0; sample < n_samples; sample++) {
            char dir[560];
            snprintf(dir, sizeof dir, "%s/%s", LP_INPUT_DIR_DEFAULT, samples[sample].name);
            int M = 0;
            LpNlSpec spec = bias_expansion_spec(lp_system_spec().lambda);
            for (int batch = first_reference / ABM_SYSTEM_BATCH; batch * ABM_SYSTEM_BATCH < n_replicates; batch++) {
                Mat block[ABM_SYSTEM_BATCH];
                int replicate[ABM_SYSTEM_BATCH];
                int count = abm_system_read_batch(dir, batch, block, replicate);
                for (int b = 0; b < count; b++) {
                    int run = replicate[b];
                    Mat y, switching;
                    LpLinNlFit fit = {0};
                    int fitted = run >= first_reference && run < n_replicates
                              && bias_expansion_fit(block[b], &y, &switching, &spec, &fit);
                    mat_free(block[b]);
                    if (run < first_reference || run >= n_replicates) continue;
                    n_fitted++;
                    if (!fitted) {
                        n_failed++;
                        continue;
                    }
                    LpRegressions lin = lp_lin_regressions(y, spec.lin), nl = lp_nl_regressions(y, fit.nl.fz, spec);
                    int usable = lin.status == 0 && nl.status == 0 && lin.d.d && nl.d.d;
                    for (int model = 0; model < BIAS_N_MODELS && usable; model++)
                        usable = !MISNAN(response_slot(&cache[model], sample, run)[0]);
                    if (usable) {
                        regressions[BIAS_LIN][M] = lin;
                        regressions[BIAS_NL][M] = nl;
                        for (int model = 0; model < BIAS_N_MODELS; model++) {
                            double *out = responses[model] + (size_t)M * bias_expansion_dim(model);
                            bias_expansion_fit_responses(model, &fit, out);
                            worst_gap = fmax(worst_gap, cache_gap(model, out, response_slot(&cache[model], sample, run)));
                        }
                        M++;
                    } else {
                        n_failed++;
                        lp_regressions_free(&lin);
                        lp_regressions_free(&nl);
                    }
                    lp_lin_nl_fit_free(&fit);
                    mat_free(switching);
                    mat_free(y);
                }
            }
            n_used[sample] = M;
            for (int model = 0; model < BIAS_N_MODELS; model++) {
                const int dim = bias_expansion_dim(model);
                double *out = (double *)bias[model].data + (size_t)sample * dim;
                for (int i = 0; i < dim; i++) out[i] = NAN;
                int status = 1;
                if (M >= 2 && model == BIAS_LIN) {
                    LpLinSimulationBias b = lp_lin_simulation_bias(regressions[model], M, spec.lin);
                    status = b.status;
                    if (!status)
                        for (int i = 0; i < LP_SYSTEM_RESPONSE_DIM; i++) out[i] = b.irf_lin_bias.d[i];
                    lp_lin_simulation_bias_free(&b);
                } else if (M >= 2) {
                    LpNlSimulationBias b = lp_nl_simulation_bias(regressions[model], M, spec);
                    status = b.status;
                    if (!status)
                        for (int i = 0; i < LP_SYSTEM_RESPONSE_DIM; i++) {
                            out[i] = b.irf_s1_bias.d[i];
                            out[LP_SYSTEM_RESPONSE_DIM + i] = b.irf_s2_bias.d[i];
                        }
                    lp_nl_simulation_bias_free(&b);
                }
                bias_status[(size_t)model * n_samples + sample] = status;
                if (status) continue;
                double squared = 0, variance = 0;
                for (int i = 0; i < dim; i++) {
                    double mean = 0, second = 0;
                    for (int r = 0; r < M; r++) mean += responses[model][(size_t)r * dim + i];
                    mean /= M;
                    for (int r = 0; r < M; r++) {
                        double deviation = responses[model][(size_t)r * dim + i] - mean;
                        second += deviation * deviation;
                    }
                    variance += second / (M - 1);
                    squared += out[i] * out[i];
                }
                mean_squared_bias[(size_t)model * n_samples + sample] = squared / dim;
                mean_variance[(size_t)model * n_samples + sample] = variance / dim;
            }
            for (int model = 0; model < BIAS_N_MODELS; model++)
                for (int r = 0; r < M; r++) lp_regressions_free(&regressions[model][r]);
            #pragma omp critical
            {
                n_done++;
                if (n_done % 100 == 0)
                    fprintf(stderr, "%d of %d configurations, %.0f s\n", n_done, n_samples, omp_get_wtime() - started);
            }
        }
        for (int model = 0; model < BIAS_N_MODELS; model++) {
            free(regressions[model]);
            free(responses[model]);
        }
    }
    double elapsed = omp_get_wtime() - started;
    if (n_samples == n_listed)
        for (int model = 0; model < BIAS_N_MODELS; model++) bias_expansion_complete(&bias[model]);

    char report_path[640];
    snprintf(report_path, sizeof report_path, "%s/lp_simulation_bias_report.txt", BIAS_EXPANSION_DIR);
    FILE *report = fopen(report_path, "w");
    assert(report && "lp_simulation_bias: cannot write the report");
    fprintf(report, "Simulation bias of the local projection responses from each configuration's reference runs\n"
                    "(runs %d to %d), montecarlo/lp_simulation_bias.c, rows: %s.\n\n", first_reference,
            n_replicates - 1, BIAS_EXPANSION_ROWS == LP_ROWS_COMMON ? "every horizon on the last horizon's rows"
                                                                    : "every horizon on all its rows");
    fprintf(report, "configurations %d of %d, reference runs refitted %ld, without a fit, a regression or a cached "
                    "response %ld\n", n_samples, n_listed, n_fitted, n_failed);
    int fewest = REFERENCE_RUNS, n_bias_failed = 0;
    for (int sample = 0; sample < n_samples; sample++) if (n_used[sample] < fewest) fewest = n_used[sample];
    for (int i = 0; i < BIAS_N_MODELS * n_samples; i++) n_bias_failed += bias_status[i] != 0;
    fprintf(report, "fewest reference runs used in one configuration: %d of %d; configurations and models without "
                    "a bias: %d\n", fewest, REFERENCE_RUNS, n_bias_failed);
    fprintf(report, "largest gap between the fitted and the cached responses, relative to the largest response of\n"
                    "its (state, variable, shock) triple: %.3e (the cache is float32)\n", worst_gap);
    fprintf(report, "wall time %.0f s on %d threads\n\n", elapsed, n_threads);
    fprintf(report, "Per configuration, the mean over the entries of the squared bias divided by the mean over the\n"
                    "entries of the response variance across its reference runs (divisor M - 1). Quantiles over\n"
                    "configurations:\n\n");
    double *ratio = malloc((size_t)n_samples * sizeof(double));
    assert(ratio);
    for (int model = 0; model < BIAS_N_MODELS; model++) {
        int n = 0;
        for (int sample = 0; sample < n_samples; sample++) {
            double v = mean_variance[(size_t)model * n_samples + sample];
            double b = mean_squared_bias[(size_t)model * n_samples + sample];
            if (v > 0 && !bias_status[(size_t)model * n_samples + sample]) ratio[n++] = b / v;
        }
        if (n)
            fprintf(report, "%s: %d configurations, 5%% %.4f, 25%% %.4f, median %.4f, 75%% %.4f, 95%% %.4f\n",
                    bias_expansion_model_label(model), n, quantile_of(ratio, n, 0.05), quantile_of(ratio, n, 0.25),
                    quantile_of(ratio, n, 0.5), quantile_of(ratio, n, 0.75), quantile_of(ratio, n, 0.95));
    }
    fclose(report);
    fprintf(stderr, "wrote %s\n", report_path);

    free(ratio);
    for (int model = 0; model < BIAS_N_MODELS; model++) {
        bias_expansion_close(&bias[model]);
        response_cache_free(&cache[model]);
    }
    free(bias_status);
    free(n_used);
    free(mean_variance);
    free(mean_squared_bias);
    lp_free_samples(samples, n_listed);
    return 0;
}
