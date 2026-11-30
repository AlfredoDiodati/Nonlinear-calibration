/*
Every run of every configuration fitted on common rows, every horizon on the
last horizon's rows (et_al's LP_ROWS_COMMON), and its response vectors written
to the caches the bias-corrected grid reads on common rows
(montecarlo/bias_expansion_files.h): the linear projection's 400 responses and
both states' 800 under the causal HP cycle at the lambda estimated on each
run's own switching series. On each horizon's own rows those caches are the
grids' own, so this program is for the common-rows setting only.

Reads the stored runs of out/simulation/abm_system/ (187 periods, 184 fitted);
the archives of simulation/abm_system_fit_lp.c only list the configurations.
Writes out/montecarlo/bias_expansion/common_rows/response_cache/ and
lp_common_rows_response_cache_report.txt beside it: runs without a response and
the wall time. Skips when both caches exist with the expected headers; --refit
fits again. Every hardware thread, one configuration per thread at a time.
*/

#include "montecarlo/bias_expansion_files.h"
#include <cblas.h>

int main(int argc, char **argv) {
    _Static_assert(BIAS_EXPANSION_ROWS == LP_ROWS_COMMON, "lp_common_rows_response_cache: only for common rows");
    int force_refit = argc > 1 && strcmp(argv[1], "--refit") == 0;
    assert((argc == 1 || force_refit) && argc <= 2 && "lp_common_rows_response_cache: the only flag is --refit");
    openblas_set_num_threads(1);
    const int n_threads = omp_get_num_procs();
    int n_samples = 0;
    LpSample *samples = lp_list_samples(LP_FIT_DIR_DEFAULT, &n_samples);
    assert(n_samples > 0 && "lp_common_rows_response_cache: no configurations listed");
    const int n_replicates = lp_count_replicates(LP_INPUT_DIR_DEFAULT, samples[0].name);

    int present = !force_refit;
    for (int model = 0; model < BIAS_N_MODELS && present; model++) {
        BiasExpansionFile c = bias_expansion_open(BIAS_EXPANSION_CACHE, model, n_samples, n_replicates,
                                                  bias_expansion_dim(model), sizeof(float), 0);
        present = c.mapping != NULL;
        bias_expansion_close(&c);
    }
    if (present) {
        fprintf(stderr, "both caches are in %s/response_cache; --refit fits again\n", BIAS_EXPANSION_DIR);
        lp_free_samples(samples, n_samples);
        return 0;
    }
    BiasExpansionFile cache[BIAS_N_MODELS];
    for (int model = 0; model < BIAS_N_MODELS; model++) {
        cache[model] = bias_expansion_open(BIAS_EXPANSION_CACHE, model, n_samples, n_replicates,
                                           bias_expansion_dim(model), sizeof(float), 1);
        /* A refit over finished files clears their headers first, so an
           interrupted refit does not leave them reading as finished. */
        memset(cache[model].mapping, 0, sizeof cache[model].header);
        bias_expansion_sync(&cache[model]);
    }

    long n_failed = 0;
    int n_done = 0;
    double started = omp_get_wtime();
    #pragma omp parallel num_threads(n_threads) reduction(+:n_failed)
    {
        double response[2 * LP_SYSTEM_RESPONSE_DIM];
        #pragma omp for schedule(dynamic)
        for (int sample = 0; sample < n_samples; sample++) {
            for (int model = 0; model < BIAS_N_MODELS; model++)
                for (int replicate = 0; replicate < n_replicates; replicate++)
                    ((float *)cache[model].data)[((size_t)sample * n_replicates + replicate) * bias_expansion_dim(model)] =
                        (float)NAN;
            char dir[560];
            snprintf(dir, sizeof dir, "%s/%s", LP_INPUT_DIR_DEFAULT, samples[sample].name);
            for (int batch = 0; batch * ABM_SYSTEM_BATCH < n_replicates; batch++) {
                Mat block[ABM_SYSTEM_BATCH];
                int replicate[ABM_SYSTEM_BATCH];
                int count = abm_system_read_batch(dir, batch, block, replicate);
                for (int b = 0; b < count; b++) {
                    Mat y, switching;
                    LpNlSpec spec;
                    LpLinNlFit fit = {0};
                    int fitted = replicate[b] < n_replicates && bias_expansion_fit(block[b], &y, &switching, &spec, &fit);
                    mat_free(block[b]);
                    if (replicate[b] >= n_replicates) continue;
                    if (!fitted) {
                        n_failed += BIAS_N_MODELS;
                        continue;
                    }
                    for (int model = 0; model < BIAS_N_MODELS; model++) {
                        int dim = bias_expansion_dim(model), finite = 1;
                        bias_expansion_fit_responses(model, &fit, response);
                        for (int i = 0; i < dim && finite; i++) finite = !MISNAN(response[i]) && !MISINF(response[i]);
                        if (!finite) {
                            n_failed++;
                            continue;
                        }
                        float *slot = (float *)cache[model].data + ((size_t)sample * n_replicates + replicate[b]) * dim;
                        for (int i = 0; i < dim; i++) slot[i] = (float)response[i];
                    }
                    lp_lin_nl_fit_free(&fit);
                    mat_free(switching);
                    mat_free(y);
                }
            }
            #pragma omp critical
            {
                n_done++;
                if (n_done % 100 == 0)
                    fprintf(stderr, "%d of %d configurations, %.0f s\n", n_done, n_samples, omp_get_wtime() - started);
            }
        }
    }
    double elapsed = omp_get_wtime() - started;
    for (int model = 0; model < BIAS_N_MODELS; model++) {
        bias_expansion_complete(&cache[model]);
        bias_expansion_close(&cache[model]);
    }
    char report_path[640];
    snprintf(report_path, sizeof report_path, "%s/lp_common_rows_response_cache_report.txt", BIAS_EXPANSION_DIR);
    FILE *report = fopen(report_path, "w");
    assert(report && "lp_common_rows_response_cache: cannot write the report");
    fprintf(report, "Common-rows responses of every run, montecarlo/lp_common_rows_response_cache.c.\n"
                    "configurations %d, runs per configuration %d, responses without a fit or not finite %ld (one per "
                    "model and run), wall time %.0f s on %d threads\n", n_samples, n_replicates, n_failed, elapsed,
            n_threads);
    fclose(report);
    fprintf(stderr, "wrote %s\n", report_path);
    lp_free_samples(samples, n_samples);
    return 0;
}
