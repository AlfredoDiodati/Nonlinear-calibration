/*
What one circular block bootstrap draw of montecarlo/common_rows_lp_benchmark_bias.c
costs, split into its parts, on run 0 of cop_0001 (379 rows): gathering the
drawn rows, the least squares solve of each model (common_rows_least_squares,
no refinement) and the responses. Each part is timed over 2000 repetitions
with one clock read per batch, first on one thread, then with every hardware
thread running the same loop on its own copy, since the program runs 16
benchmarks side by side and small BLAS calls can contend.

Writes out/benchmarks/common_rows_bootstrap_cost.txt.
*/

#include "montecarlo/common_rows_lp.h"
#include "montecarlo/block_bootstrap.h"
#include "applications/abm_system_lp.h"
#include <cblas.h>
#include <omp.h>
#include <stdio.h>

#define REPS 2000
#define REPORT "out/benchmarks/common_rows_bootstrap_cost.txt"

typedef struct { double gather, lin, nl, responses; } Times;

static Times time_parts(const CommonRowsDesign *design, const mreal *d) {
    const int m = design->n_rows, q = COMMON_ROWS_N_TARGETS, n_nl = design->x_nl.c, n_lin = design->x_lin.c;
    Mat x_lin = mat_new(m, n_lin), x_nl = mat_new(m, n_nl), y = mat_new(m, q);
    mreal *beta = malloc((size_t)n_nl * q * sizeof(mreal));
    double *response = malloc(2 * COMMON_ROWS_RESPONSE_DIM * sizeof(double));
    int *rows = malloc((size_t)m * sizeof(int));
    Rng rng = rng_new(1, (uint64_t)omp_get_thread_num());
    Times t;
    double start = omp_get_wtime();
    for (int r = 0; r < REPS; r++) {
        circular_block_bootstrap_rows(&rng, m, 2, rows);
        for (int i = 0; i < m; i++) {
            memcpy(&AT(x_lin, i, 0), &AT(design->x_lin, rows[i], 0), (size_t)n_lin * sizeof(mreal));
            memcpy(&AT(x_nl, i, 0), &AT(design->x_nl, rows[i], 0), (size_t)n_nl * sizeof(mreal));
            memcpy(&AT(y, i, 0), &AT(design->targets, rows[i], 0), (size_t)q * sizeof(mreal));
        }
    }
    t.gather = (omp_get_wtime() - start) / REPS;
    start = omp_get_wtime();
    for (int r = 0; r < REPS; r++) common_rows_least_squares(x_lin, y, 0, beta, NULL);
    t.lin = (omp_get_wtime() - start) / REPS;
    start = omp_get_wtime();
    for (int r = 0; r < REPS; r++) common_rows_least_squares(x_nl, y, 0, beta, NULL);
    t.nl = (omp_get_wtime() - start) / REPS;
    start = omp_get_wtime();
    for (int r = 0; r < REPS; r++) common_rows_responses(COMMON_ROWS_NL, beta, d, response);
    t.responses = (omp_get_wtime() - start) / REPS;
    free(rows);
    free(response);
    free(beta);
    mat_free(y);
    mat_free(x_nl);
    mat_free(x_lin);
    return t;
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
    int ok = common_rows_weight(y, switching, &fz, &lambda);
    assert(ok);
    CommonRowsDesign design = common_rows_design(y, fz);
    CommonRowsFit *fit = malloc(sizeof(CommonRowsFit));
    common_rows_fit_design(&design, 1, fit);

    FILE *report = fopen(REPORT, "w");
    assert(report);
    fprintf(report, "One bootstrap draw's parts, microseconds per call, %d repetitions, block length 2, 379 rows\n\n", REPS);
    Times one = time_parts(&design, fit->d);
    fprintf(report, "1 thread:  gather %.1f, lin solve %.1f, nl solve %.1f, responses %.1f\n", 1e6 * one.gather,
            1e6 * one.lin, 1e6 * one.nl, 1e6 * one.responses);
    int n_threads = omp_get_num_procs();
    Times all[256];
    #pragma omp parallel num_threads(n_threads)
    all[omp_get_thread_num()] = time_parts(&design, fit->d);
    Times mean = { 0, 0, 0, 0 };
    for (int i = 0; i < n_threads; i++) {
        mean.gather += all[i].gather / n_threads;
        mean.lin += all[i].lin / n_threads;
        mean.nl += all[i].nl / n_threads;
        mean.responses += all[i].responses / n_threads;
    }
    fprintf(report, "%d threads, mean per thread: gather %.1f, lin solve %.1f, nl solve %.1f, responses %.1f\n",
            n_threads, 1e6 * mean.gather, 1e6 * mean.lin, 1e6 * mean.nl, 1e6 * mean.responses);
    fclose(report);
    free(fit);
    common_rows_design_free(&design);
    mat_free(fz);
    mat_free(switching);
    mat_free(y);
    for (int b = 0; b < count; b++) mat_free(block[b]);
    return 0;
}
