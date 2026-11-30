/*
What one circular block bootstrap draw of montecarlo/lp_benchmark_bias.c
costs: a draw of every horizon's own rows (block length 2), each solved by
lp_regressions_weighted_least_squares, and the responses, on run 0 of
cop_0001 (397 fitted periods). Timed over 1000 draws per model with one clock read per
batch, first on one thread, then with every hardware thread running the same
loop on its own buffers, as the program runs 16 benchmarks side by side.

Writes out/benchmarks/lp_bootstrap_cost.txt.
*/

#include "montecarlo/lp_regressions.h"
#include "montecarlo/block_bootstrap.h"
#include "applications/abm_system_lp.h"
#include <cblas.h>
#include <omp.h>
#include <stdio.h>

#define DRAWS 1000
#define REPORT "out/benchmarks/lp_bootstrap_cost.txt"

typedef mreal Coefficients[LP_REGRESSIONS_MAX_REGRESSORS * LP_REGRESSIONS_K];

/* Seconds per draw of every horizon, for one model. */
static double time_draws(int model, const LpRegressionsDesign *design, const mreal *d) {
    const int n_rows = design->n_rows, n = LP_REGRESSIONS_MAX_REGRESSORS, K = LP_REGRESSIONS_K;
    int *rows = malloc((size_t)n_rows * sizeof(int)), *counts = malloc((size_t)n_rows * sizeof(int));
    double *gram = malloc((size_t)n * n * sizeof(double)), *cross = malloc((size_t)n * K * sizeof(double));
    double *scale = malloc((size_t)n * sizeof(double));
    double *response = malloc(2 * LP_REGRESSIONS_RESPONSE_DIM * sizeof(double));
    Coefficients *beta = malloc((size_t)LP_REGRESSIONS_HOR * sizeof(Coefficients));
    Rng rng = rng_new(1, (uint64_t)omp_get_thread_num());
    double start = omp_get_wtime();
    for (int r = 0; r < DRAWS; r++) {
        for (int h = 1; h <= LP_REGRESSIONS_HOR; h++) {
            Mat x = lp_regressions_x(design, model, h), y = lp_regressions_targets(design, h);
            circular_block_bootstrap_rows(&rng, x.r, 2, rows);
            for (int i = 0; i < x.r; i++) counts[i] = 0;
            for (int i = 0; i < x.r; i++) counts[rows[i]]++;
            lp_regressions_weighted_least_squares(x, y, counts, gram, cross, scale, beta[h - 1]);
        }
        lp_regressions_responses(model, (const Coefficients *)beta, d, response);
    }
    double seconds = (omp_get_wtime() - start) / DRAWS;
    free(beta);
    free(response);
    free(scale);
    free(cross);
    free(gram);
    free(counts);
    free(rows);
    return seconds;
}

int main(void) {
    openblas_set_num_threads(1);
    mkdir("out/benchmarks", 0755);
    char dir[600];
    snprintf(dir, sizeof dir, "%s/cop_0001", LP_INPUT_DIR_DEFAULT);
    Mat block[ABM_SYSTEM_BATCH];
    int replicate[ABM_SYSTEM_BATCH];
    int count = abm_system_read_batch(dir, 0, block, replicate);
    assert(count > 0);
    Mat y, switching, fz;
    double lambda;
    lp_system_from_stored(block[0], &y, &switching);
    int ok = lp_regressions_weight(y, switching, &fz, &lambda);
    assert(ok);
    LpRegressionsDesign design = lp_regressions_design(y, fz);
    LpRegressionsFit *fit = malloc(sizeof(LpRegressionsFit));
    lp_regressions_fit_design(&design, 1, fit);

    FILE *report = fopen(REPORT, "w");
    assert(report);
    fprintf(report, "One bootstrap draw of every horizon, microseconds, %d draws, block length 2\n\n", DRAWS);
    const int n_threads = omp_get_num_procs();
    for (int model = 0; model < LP_REGRESSIONS_N_MODELS; model++) {
        double one = time_draws(model, &design, fit->d);
        double all[256], mean = 0;
        #pragma omp parallel num_threads(n_threads)
        all[omp_get_thread_num()] = time_draws(model, &design, fit->d);
        for (int i = 0; i < n_threads; i++) mean += all[i] / n_threads;
        fprintf(report, "%s: 1 thread %.1f, %d threads side by side %.1f per thread\n", model ? "state-dependent" : "linear",
                1e6 * one, n_threads, 1e6 * mean);
    }
    fclose(report);
    free(fit);
    lp_regressions_design_free(&design);
    mat_free(fz);
    mat_free(switching);
    mat_free(y);
    for (int b = 0; b < count; b++) mat_free(block[b]);
    return 0;
}
