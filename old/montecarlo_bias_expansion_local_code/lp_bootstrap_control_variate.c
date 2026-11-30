/*
Whether subtracting each bootstrap draw's linear term lowers the Monte Carlo
error of the bias the circular block bootstrap of montecarlo/lp_benchmark_bias.c
estimates, and by how much.

For horizon h of a benchmark with estimate beta_hat, residuals u_hat and
x'x = G, a draw with row counts w gives beta* from x' W x beta* = x' W y. Its
first-order term is L* = beta_hat + G^-1 x' W u_hat. Under the circular block
bootstrap every row's expected count is exactly 1, so E*[x' W u_hat] = x' u_hat
= 0 by the normal equations and E*[L*] = beta_hat. The responses are linear in
the coefficients with d held fixed, so with g the response map

    plain            b_d = mean over draws of g(beta*) - g(beta_hat)
    control variate  b_d = mean over draws of g(beta*) - g(L*)

have the same expectation; the second leaves out the linear term, which carries
most of each draw's deviation and none of the bias.

Benchmarks: run 0 of the first 16 configurations (cop_0001 to cop_0016), both
models, the block length of montecarlo/lp_benchmark_bias.c, 10,000 draws of
every horizon, the same draws for both estimators, seeds as in that program.
Measured, over every entry at horizons 1 to 15 of every benchmark:

- the ratio of the control variate's Monte Carlo standard error to the plain
  one's at 10,000 draws, quantiles;
- the gap between the two estimates at 10,000 draws in units of the plain
  standard error, quantiles: both estimate the same number, so it should look
  like the gap between two noisy estimates of it;
- per estimator, at how many draws (1000 to 10000 in steps of 1000) the
  document's stopping rule, every entry's standard error at most 10% of its
  estimate, is first met, or never.

Writes out/studies/lp_bootstrap_control_variate_report.txt.
*/

#include "montecarlo/bias_expansion_files.h"
#include "montecarlo/block_bootstrap.h"
#include <cblas.h>

#define N_BENCHMARKS 16
#define STEP 1000
#define MAX_DRAWS 10000
#define BOOTSTRAP_SEED 20261128
#define REPORT "out/studies/lp_bootstrap_control_variate_report.txt"

typedef mreal Coefficients[LP_REGRESSIONS_MAX_REGRESSORS * LP_REGRESSIONS_K];

static int compare_double(const void *a, const void *b) {
    double x = *(const double *)a, y = *(const double *)b;
    return (x > y) - (x < y);
}

/* The median Politis-White length of montecarlo/lp_benchmark_bias.c. */
static int block_length(int model, const LpRegressionsDesign *design, const LpRegressionsFit *fit, double *residual,
                        double *z, int *lengths) {
    const int K = LP_REGRESSIONS_K;
    int count = 0;
    for (int h = 1; h <= LP_REGRESSIONS_HOR; h++) {
        Mat x = lp_regressions_x(design, model, h), y = lp_regressions_targets(design, h);
        for (int t = 0; t < x.r; t++)
            for (int k = 0; k < K; k++) {
                double fitted = 0;
                for (int c = 0; c < x.c; c++) fitted += (double)AT(x, t, c) * fit->beta[model][h - 1][c * K + k];
                residual[t * K + k] = (double)AT(y, t, k) - fitted;
            }
        for (int k = 0; k < K; k++)
            for (int s = 0; s < lp_regressions_n_states(model); s++)
                for (int a = 0; a < K; a++) {
                    int column = lp_regressions_first_lag_column(s, a);
                    for (int t = 0; t < x.r; t++) z[t] = -(double)AT(x, t, column) * residual[t * K + k];
                    int length = politis_white_circular_block_length(z, x.r, x.r);
                    if (length > 0) lengths[count++] = length;
                }
    }
    return count ? block_length_median(lengths, count) : 1;
}

/* Lower Cholesky factor of a, n x n, in place, by rows; returns 0 on success. */
static int cholesky(double *a, int n) {
    for (int k = 0; k < n; k++) {
        double pivot = a[k * n + k];
        for (int l = 0; l < k; l++) pivot -= a[k * n + l] * a[k * n + l];
        if (!(pivot > 0)) return k + 1;
        a[k * n + k] = sqrt(pivot);
        for (int i = k + 1; i < n; i++) {
            double s = a[i * n + k];
            for (int l = 0; l < k; l++) s -= a[i * n + l] * a[k * n + l];
            a[i * n + k] = s / a[k * n + k];
        }
    }
    return 0;
}

/* Solves (L L') x = b in place for q right-hand sides, b n x q. */
static void cholesky_solve(const double *L, int n, double *b, int q) {
    for (int a = 0; a < n; a++) {
        for (int l = 0; l < a; l++)
            for (int j = 0; j < q; j++) b[a * q + j] -= L[a * n + l] * b[l * q + j];
        for (int j = 0; j < q; j++) b[a * q + j] /= L[a * n + a];
    }
    for (int a = n - 1; a >= 0; a--) {
        for (int l = a + 1; l < n; l++)
            for (int j = 0; j < q; j++) b[a * q + j] -= L[l * n + a] * b[l * q + j];
        for (int j = 0; j < q; j++) b[a * q + j] /= L[a * n + a];
    }
}

typedef struct {
    int n_entries;
    double se_ratio[2 * LP_REGRESSIONS_RESPONSE_DIM], gap[2 * LP_REGRESSIONS_RESPONSE_DIM];
    int first_met[2];
} Outcome;

static Outcome study(int model, const LpRegressionsDesign *design, const LpRegressionsFit *fit, Rng *rng) {
    const int K = LP_REGRESSIONS_K, hor = LP_REGRESSIONS_HOR, dim = lp_regressions_response_dim(model);
    const int n_rows = design->n_rows, nmax = LP_REGRESSIONS_MAX_REGRESSORS;
    double *residual = malloc((size_t)hor * n_rows * K * sizeof(double)), *z = malloc((size_t)n_rows * sizeof(double));
    int *lengths = malloc((size_t)hor * K * 2 * K * sizeof(int));
    int *rows = malloc((size_t)n_rows * sizeof(int)), *counts = malloc((size_t)n_rows * sizeof(int));
    double *factor = malloc((size_t)hor * nmax * nmax * sizeof(double));
    double *gram = malloc((size_t)nmax * nmax * sizeof(double)), *cross = malloc((size_t)nmax * K * sizeof(double));
    double *scale = malloc((size_t)nmax * sizeof(double)), *linear = malloc((size_t)nmax * K * sizeof(double));
    Coefficients *beta = malloc((size_t)hor * sizeof(Coefficients)), *beta_linear = malloc((size_t)hor * sizeof(Coefficients));
    double *response = malloc((size_t)dim * sizeof(double)), *response_linear = malloc((size_t)dim * sizeof(double));
    double *sum[2], *sum_squares[2];
    for (int e = 0; e < 2; e++) {
        sum[e] = calloc((size_t)dim, sizeof(double));
        sum_squares[e] = calloc((size_t)dim, sizeof(double));
    }
    const int length = block_length(model, design, fit, residual, z, lengths);
    for (int h = 1; h <= hor; h++) {
        Mat x = lp_regressions_x(design, model, h), y = lp_regressions_targets(design, h);
        const int n = x.c;
        double *G = factor + (size_t)(h - 1) * nmax * nmax;
        for (int a = 0; a < n; a++)
            for (int c = 0; c < n; c++) {
                double s = 0;
                for (int t = 0; t < x.r; t++) s += (double)AT(x, t, a) * AT(x, t, c);
                G[a * n + c] = s;
            }
        int status = cholesky(G, n);
        assert(status == 0);
        double *u = residual + (size_t)(h - 1) * n_rows * K;
        for (int t = 0; t < x.r; t++)
            for (int k = 0; k < K; k++) {
                double fitted = 0;
                for (int c = 0; c < n; c++) fitted += (double)AT(x, t, c) * fit->beta[model][h - 1][c * K + k];
                u[t * K + k] = (double)AT(y, t, k) - fitted;
            }
    }
    Outcome o;
    o.first_met[0] = o.first_met[1] = 0;
    for (int draws = 0; draws < MAX_DRAWS;) {
        for (int step = 0; step < STEP; step++) {
            for (int h = 1; h <= hor; h++) {
                Mat x = lp_regressions_x(design, model, h), y = lp_regressions_targets(design, h);
                const int m = x.r, n = x.c;
                int status;
                do {
                    circular_block_bootstrap_rows(rng, m, length < m ? length : m, rows);
                    for (int i = 0; i < m; i++) counts[i] = 0;
                    for (int i = 0; i < m; i++) counts[rows[i]]++;
                    status = lp_regressions_weighted_least_squares(x, y, counts, gram, cross, scale, beta[h - 1]);
                } while (status);
                const double *u = residual + (size_t)(h - 1) * n_rows * K;
                for (int i = 0; i < n * K; i++) linear[i] = 0;
                for (int t = 0; t < m; t++) {
                    if (!counts[t]) continue;
                    for (int a = 0; a < n; a++) {
                        double s = counts[t] * (double)AT(x, t, a);
                        for (int k = 0; k < K; k++) linear[a * K + k] += s * u[t * K + k];
                    }
                }
                cholesky_solve(factor + (size_t)(h - 1) * nmax * nmax, n, linear, K);
                for (int i = 0; i < n * K; i++) beta_linear[h - 1][i] = (mreal)(fit->beta[model][h - 1][i] + linear[i]);
            }
            lp_regressions_responses(model, (const Coefficients *)beta, fit->d, response);
            lp_regressions_responses(model, (const Coefficients *)beta_linear, fit->d, response_linear);
            for (int i = 0; i < dim; i++) {
                double plain = response[i] - fit->response[model][i], controlled = response[i] - response_linear[i];
                sum[0][i] += plain;
                sum_squares[0][i] += plain * plain;
                sum[1][i] += controlled;
                sum_squares[1][i] += controlled * controlled;
            }
        }
        draws += STEP;
        for (int e = 0; e < 2; e++) {
            if (o.first_met[e]) continue;
            int met = 1;
            for (int i = 0; i < dim && met; i++) {
                double mean = sum[e][i] / draws, variance = (sum_squares[e][i] - draws * mean * mean) / (draws - 1);
                met = sqrt(fmax(variance, 0) / draws) <= 0.1 * fabs(mean);
            }
            if (met) o.first_met[e] = draws;
        }
    }
    o.n_entries = 0;
    for (int s = 0; s < lp_regressions_n_states(model); s++)
        for (int k = 0; k < K; k++)
            for (int h = 1; h <= hor; h++)
                for (int j = 0; j < K; j++) {
                    int i = lp_regressions_response_index(s, k, h, j);
                    double se[2], mean[2];
                    for (int e = 0; e < 2; e++) {
                        mean[e] = sum[e][i] / MAX_DRAWS;
                        se[e] = sqrt(fmax((sum_squares[e][i] - MAX_DRAWS * mean[e] * mean[e]) / (MAX_DRAWS - 1), 0)
                                     / MAX_DRAWS);
                    }
                    o.se_ratio[o.n_entries] = se[1] / se[0];
                    o.gap[o.n_entries] = fabs(mean[1] - mean[0]) / se[0];
                    o.n_entries++;
                }
    for (int e = 0; e < 2; e++) {
        free(sum[e]);
        free(sum_squares[e]);
    }
    free(response_linear);
    free(response);
    free(beta_linear);
    free(beta);
    free(linear);
    free(scale);
    free(cross);
    free(gram);
    free(factor);
    free(counts);
    free(rows);
    free(lengths);
    free(z);
    free(residual);
    return o;
}

int main(void) {
    openblas_set_num_threads(1);
    mkdir("out/studies", 0755);
    int n_listed = 0;
    LpSample *samples = lp_list_samples(LP_FIT_DIR_DEFAULT, &n_listed);
    const int n_benchmark_runs = lp_count_replicates(LP_INPUT_DIR_DEFAULT, samples[0].name) - REFERENCE_RUNS;
    Outcome *outcome = malloc((size_t)N_BENCHMARKS * LP_REGRESSIONS_N_MODELS * sizeof(Outcome));
    assert(outcome);
    #pragma omp parallel for schedule(dynamic, 1) num_threads(omp_get_num_procs())
    for (int task = 0; task < N_BENCHMARKS * LP_REGRESSIONS_N_MODELS; task++) {
        int sample = task / LP_REGRESSIONS_N_MODELS, model = task % LP_REGRESSIONS_N_MODELS;
        char dir[560];
        snprintf(dir, sizeof dir, "%s/%s", LP_INPUT_DIR_DEFAULT, samples[sample].name);
        Mat block[ABM_SYSTEM_BATCH];
        int replicate[ABM_SYSTEM_BATCH];
        int count = abm_system_read_batch(dir, 0, block, replicate);
        assert(count > 0 && replicate[0] == 0);
        Mat y, switching, fz;
        double lambda;
        lp_system_from_stored(block[0], &y, &switching);
        for (int b = 0; b < count; b++) mat_free(block[b]);
        int ok = lp_regressions_weight(y, switching, &fz, &lambda);
        assert(ok);
        LpRegressionsDesign design = lp_regressions_design(y, fz);
        LpRegressionsFit *fit = malloc(sizeof(LpRegressionsFit));
        lp_regressions_fit_design(&design, 1, fit);
        assert(fit->status == 0);
        Rng rng = rng_new(BOOTSTRAP_SEED, ((uint64_t)samples[sample].index * n_benchmark_runs + 0)
                                              * LP_REGRESSIONS_N_MODELS + model);
        outcome[task] = study(model, &design, fit, &rng);
        free(fit);
        lp_regressions_design_free(&design);
        mat_free(fz);
        mat_free(switching);
        mat_free(y);
    }

    FILE *report = fopen(REPORT, "w");
    assert(report);
    fprintf(report, "Control variate for the circular block bootstrap bias, run 0 of cop_0001 to cop_%04d, 10,000 draws\n"
                    "of every horizon, the same draws for both estimators, entries at horizons 1 to 15.\n",
            samples[N_BENCHMARKS - 1].index);
    double *pool = malloc((size_t)N_BENCHMARKS * 2 * LP_REGRESSIONS_RESPONSE_DIM * sizeof(double));
    assert(pool);
    for (int model = 0; model < LP_REGRESSIONS_N_MODELS; model++) {
        fprintf(report, "\n%s\n", model_label[bias_expansion_cache_model[model]]);
        for (int which = 0; which < 2; which++) {
            int n = 0;
            for (int b = 0; b < N_BENCHMARKS; b++) {
                const Outcome *o = &outcome[b * LP_REGRESSIONS_N_MODELS + model];
                for (int i = 0; i < o->n_entries; i++) pool[n++] = which ? o->gap[i] : o->se_ratio[i];
            }
            qsort(pool, (size_t)n, sizeof(double), compare_double);
            fprintf(report, "%s over %d entries: 5%% %.3f, median %.3f, 95%% %.3f, largest %.3f\n",
                    which ? "gap between the estimates / plain standard error"
                          : "control variate standard error / plain standard error",
                    n, pool[n / 20], pool[n / 2], pool[n * 19 / 20], pool[n - 1]);
        }
        for (int e = 0; e < 2; e++) {
            fprintf(report, "%s: draws at which the stopping rule is first met, per benchmark:",
                    e ? "control variate" : "plain");
            for (int b = 0; b < N_BENCHMARKS; b++) {
                int met = outcome[b * LP_REGRESSIONS_N_MODELS + model].first_met[e];
                if (met) fprintf(report, " %d", met);
                else fprintf(report, " never");
            }
            fprintf(report, "\n");
        }
    }
    fclose(report);
    free(pool);
    free(outcome);
    lp_free_samples(samples, n_listed);
    fprintf(stderr, "wrote %s\n", REPORT);
    return 0;
}
