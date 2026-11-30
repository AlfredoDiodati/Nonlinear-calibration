/*
Whether montecarlo/lp_regressions.h solves the regressions of every horizon of
the linear and the state-dependent local projections as et_al does, and keeps
the coefficients and x'x / m the bias is computed from.

Data: the stored runs 0 to 9 of cop_0001 and of cop_0500 in
out/dataset/abm_system/ (400 periods, 397 fitted), each with lambda estimated
on its own switching series and et_al's causal weight at it.

1. The lambda each run's weight uses equals the one stored for the same run
   in out/applications/abm_system_fit_lp_causal_hp_estimated_lambda/, so the
   weight is the one the main grid's state-dependent model was fitted with.
2. Against a long double reference written here from the definitions, horizon
   h's regression built row by row over t = p .. N - h from y and the weight
   and solved from its own normal equations by Gaussian elimination with
   partial pivoting: x'x / m of every horizon to 1e-12 relative to its largest
   entry, d to 1e-10, every response within 1e-9 of the largest response of
   its (state, variable, shock) triple.
3. Against et_al's lp_lin_and_nl_causal at the same lambda: every response of
   both models within 1e-9 of the largest response of its triple.
4. Horizon 0 of every response vector is d, and d has a unit diagonal and a
   zero upper triangle.
5. The count-weighted solve the bootstrap uses,
   lp_regressions_weighted_least_squares, at horizons 1, 8 and 15: with every
   count 1 against the fit, and with the counts of one circular block draw
   (block length 3, rng_new(20261203, run)) against the drawn rows gathered
   and solved by lp_regressions_least_squares with refinement, every
   coefficient within 1e-9 of the largest coefficient of that regression.

6. The control variate of docs/bias_expansion_requirements.md, (6.1), on run
   0 of cop_0001, state-dependent model, horizon 8, block length 3,
   rng_new(20261204, 0), lp_regressions_control_variate_draw with
   u = y - x beta_hat: the rows of (x'x)^-1 of the 10 first-lag coefficients
   times x'x give the unit rows to 1e-10; beta* - beta_hat from x' W u equals
   the draw solved from x' W y minus beta_hat to 1e-9 of its largest entry;
   the first-lag rows of L* - beta_hat equal (x'x)^-1 x' W u in long double to
   1e-10 of their largest entry; and over 4000 draws their mean, whose
   bootstrap expectation is exactly 0, is within 5 standard errors of 0 for
   every entry.

Writes out/tests/lp_regressions_correctness_report.txt. Exits 1 on any failure.
*/

#include "montecarlo/lp_regressions.h"
#include "montecarlo/block_bootstrap.h"
#include "applications/abm_system_lp.h"
#include <stdio.h>

#define REPORT "out/tests/lp_regressions_correctness_report.txt"
#define ARCHIVE_DIR "out/applications/abm_system_fit_lp_causal_hp_estimated_lambda"
#define N_RUNS 10
#define N_MEAN_DRAWS 4000

static int failures = 0;

static void check(FILE *report, int ok, const char *what, double measured) {
    fprintf(report, "%s  %s (measured %.3e)\n", ok ? "pass" : "FAIL", what, measured);
    if (!ok) failures++;
}

/* Solves a x = b in place, n x n, long double, partial pivoting. */
static void solve_long_double(long double *a, long double *b, int n) {
    for (int col = 0; col < n; col++) {
        int pivot = col;
        for (int r = col + 1; r < n; r++)
            if (fabsl(a[r * n + col]) > fabsl(a[pivot * n + col])) pivot = r;
        if (pivot != col) {
            for (int c = 0; c < n; c++) {
                long double t = a[col * n + c];
                a[col * n + c] = a[pivot * n + c];
                a[pivot * n + c] = t;
            }
            long double t = b[col];
            b[col] = b[pivot];
            b[pivot] = t;
        }
        for (int r = col + 1; r < n; r++) {
            long double f = a[r * n + col] / a[col * n + col];
            for (int c = col; c < n; c++) a[r * n + c] -= f * a[col * n + c];
            b[r] -= f * b[col];
        }
    }
    for (int r = n - 1; r >= 0; r--) {
        long double s = b[r];
        for (int c = r + 1; c < n; c++) s -= a[r * n + c] * b[c];
        b[r] = s / a[r * n + r];
    }
}

/* Regressor c of the model at period t, from the definitions. */
static long double regressor(int model, Mat y, Mat fz, int t, int c) {
    const int K = LP_REGRESSIONS_K, p = LP_REGRESSIONS_P;
    if (c == 0) return 1;
    int block = (c - 1) / (K * p), within = (c - 1) % (K * p);
    int lag = within / K + 1, m = within % K;
    long double value = AT(y, m, t - lag);
    if (model == LP_REGRESSIONS_LIN) return value;
    long double weight = AT(fz, t, 0);
    return block == 0 ? (1 - weight) * value : weight * value;
}

/* The reference x'x / m (n x n) and coefficients (n x K) of horizon h. */
static void reference_fit(int model, int h, Mat y, Mat fz, long double *gram, long double *beta) {
    const int K = LP_REGRESSIONS_K, p = LP_REGRESSIONS_P, N = y.c, n = lp_regressions_n_regressors(model);
    const int m = N - p - h + 1;
    long double a[41 * 41], b[41];
    for (int c = 0; c < n; c++)
        for (int e = 0; e < n; e++) {
            long double s = 0;
            for (int t = p; t <= N - h; t++) s += regressor(model, y, fz, t, c) * regressor(model, y, fz, t, e);
            gram[c * n + e] = s / m;
        }
    for (int k = 0; k < K; k++) {
        for (int i = 0; i < n * n; i++) a[i] = gram[i];
        for (int c = 0; c < n; c++) {
            long double s = 0;
            for (int t = p; t <= N - h; t++) s += regressor(model, y, fz, t, c) * AT(y, k, t + h - 1);
            b[c] = s / m;
        }
        solve_long_double(a, b, n);
        for (int c = 0; c < n; c++) beta[c * K + k] = b[c];
    }
}

/* The reference d from the linear horizon-1 reference coefficients. */
static void reference_d(Mat y, const long double *beta_1, long double *d) {
    const int K = LP_REGRESSIONS_K, p = LP_REGRESSIONS_P, N = y.c, n = lp_regressions_n_regressors(LP_REGRESSIONS_LIN);
    const int m = N - p;
    long double sigma[25] = { 0 }, chol[25] = { 0 };
    for (int t = p; t < N; t++) {
        long double u[5];
        for (int k = 0; k < K; k++) {
            long double fitted = 0;
            for (int c = 0; c < n; c++) fitted += regressor(LP_REGRESSIONS_LIN, y, (Mat){0}, t, c) * beta_1[c * K + k];
            u[k] = AT(y, k, t) - fitted;
        }
        for (int a = 0; a < K; a++)
            for (int b = 0; b < K; b++) sigma[a * K + b] += u[a] * u[b] / m;
    }
    for (int j = 0; j < K; j++)
        for (int i = j; i < K; i++) {
            long double s = sigma[i * K + j];
            for (int l = 0; l < j; l++) s -= chol[i * K + l] * chol[j * K + l];
            chol[i * K + j] = i == j ? sqrtl(s) : s / chol[j * K + j];
        }
    for (int a = 0; a < K; a++)
        for (int j = 0; j < K; j++) d[a * K + j] = chol[a * K + j] / chol[j * K + j];
}

/* The largest gap between two response vectors, each entry relative to the
   largest entry of its (state, variable, shock) triple in expected. */
static double response_gap(int model, const double *got, const double *expected) {
    const int K = LP_REGRESSIONS_K, hor = LP_REGRESSIONS_HOR;
    double worst = 0;
    for (int s = 0; s < lp_regressions_n_states(model); s++)
        for (int k = 0; k < K; k++)
            for (int j = 0; j < K; j++) {
                double scale = 0;
                for (int h = 0; h <= hor; h++)
                    scale = fmax(scale, fabs(expected[lp_regressions_response_index(s, k, h, j)]));
                for (int h = 0; h <= hor; h++) {
                    int at = lp_regressions_response_index(s, k, h, j);
                    if (scale > 0) worst = fmax(worst, fabs(got[at] - expected[at]) / scale);
                }
            }
    return worst;
}

int main(void) {
    mkdir("out/tests", 0755);
    FILE *report = fopen(REPORT, "w");
    assert(report);
    const char *configurations[2] = { "cop_0001", "cop_0500" };
    const int K = LP_REGRESSIONS_K, hor = LP_REGRESSIONS_HOR;
    double worst_lambda = 0, worst_gram = 0, worst_response = 0, worst_d = 0, worst_etal = 0, worst_weighted = 0;
    double worst_delta = INFINITY, worst_linear = INFINITY, worst_first_rows = INFINITY, worst_mean = 0;
    int horizon_zero_ok = 1, n_compared = 0;
    LpRegressionsFit *fit = malloc(sizeof(LpRegressionsFit));
    long double (*ref_beta)[41 * 5] = malloc((size_t)hor * sizeof *ref_beta);
    long double *ref_gram = malloc(41 * 41 * sizeof(long double));
    mreal (*beta_real)[LP_REGRESSIONS_MAX_REGRESSORS * LP_REGRESSIONS_K] = malloc((size_t)hor * sizeof *beta_real);
    double *ref_response = malloc(2 * LP_REGRESSIONS_RESPONSE_DIM * sizeof(double));
    double *etal_response = malloc(2 * LP_REGRESSIONS_RESPONSE_DIM * sizeof(double));
    assert(fit && ref_beta && ref_gram && beta_real && ref_response && etal_response);

    for (int c = 0; c < 2; c++) {
        char archive[600], dir[600];
        snprintf(archive, sizeof archive, "%s/%s.npz", ARCHIVE_DIR, configurations[c]);
        snprintf(dir, sizeof dir, "%s/%s", LP_INPUT_DIR_DEFAULT, configurations[c]);
        int n_records = 0;
        LpSystemRecord *records = lp_system_read_weighted_archive(archive, lp_system_spec(),
                                                                  lp_system_state_weight(1, 1), &n_records);
        assert(records && "lp_regressions_correctness: the stored fits of the main grid's weight are missing");
        Mat block[ABM_SYSTEM_BATCH];
        int replicate[ABM_SYSTEM_BATCH];
        int count = abm_system_read_batch(dir, 0, block, replicate);
        assert(count == N_RUNS);
        for (int b = 0; b < count; b++) {
            Mat y, switching, fz;
            lp_system_from_stored(block[b], &y, &switching);
            double lambda;
            int ok = lp_regressions_weight(y, switching, &fz, &lambda);
            assert(ok);
            const LpSystemRecord *stored = NULL;
            for (int r = 0; r < n_records; r++)
                if (records[r].replicate == replicate[b]) stored = &records[r];
            assert(stored);
            worst_lambda = fmax(worst_lambda, fabs(lambda - stored->lambda) / fabs(stored->lambda));

            LpRegressionsDesign design = lp_regressions_design(y, fz);
            lp_regressions_fit_design(&design, 1, fit);
            assert(fit->status == 0);

            LpNlSpec spec = lp_system_spec();
            spec.lambda = lambda;
            LpLinNlFit etal = lp_lin_and_nl_causal(y, switching, spec, (LpBands){0});
            assert(etal.lin.d.d && etal.nl.d.d);

            long double d_ref[25];
            for (int model = 0; model < LP_REGRESSIONS_N_MODELS; model++) {
                const int n = lp_regressions_n_regressors(model);
                for (int h = 1; h <= hor; h++) {
                    reference_fit(model, h, y, fz, ref_gram, ref_beta[h - 1]);
                    double scale = 0;
                    for (int i = 0; i < n * n; i++) scale = fmax(scale, fabs((double)ref_gram[i]));
                    for (int i = 0; i < n * n; i++)
                        worst_gram = fmax(worst_gram, fabs((double)(fit->gram[model][h - 1][i] - ref_gram[i])) / scale);
                    for (int i = 0; i < n * K; i++) beta_real[h - 1][i] = (mreal)ref_beta[h - 1][i];
                }
                if (model == LP_REGRESSIONS_LIN) {
                    reference_d(y, ref_beta[0], d_ref);
                    for (int i = 0; i < K * K; i++) worst_d = fmax(worst_d, fabs((double)(fit->d[i] - d_ref[i])));
                }
                mreal d_real[25];
                for (int i = 0; i < K * K; i++) d_real[i] = (mreal)d_ref[i];
                lp_regressions_responses(model, (const mreal (*)[LP_REGRESSIONS_MAX_REGRESSORS * LP_REGRESSIONS_K])beta_real,
                                         d_real, ref_response);
                worst_response = fmax(worst_response, response_gap(model, fit->response[model], ref_response));
                const Tensor *irf[2] = { model == LP_REGRESSIONS_LIN ? &etal.lin.irf_lin_mean : &etal.nl.irf_s1_mean,
                                         &etal.nl.irf_s2_mean };
                for (int s = 0; s < lp_regressions_n_states(model); s++)
                    for (int i = 0; i < LP_REGRESSIONS_RESPONSE_DIM; i++)
                        etal_response[s * LP_REGRESSIONS_RESPONSE_DIM + i] = irf[s]->d[i];
                worst_etal = fmax(worst_etal, response_gap(model, fit->response[model], etal_response));
                for (int s = 0; s < lp_regressions_n_states(model); s++)
                    for (int k = 0; k < K; k++)
                        for (int j = 0; j < K; j++)
                            if (fit->response[model][lp_regressions_response_index(s, k, 0, j)] != fit->d[k * K + j])
                                horizon_zero_ok = 0;

                const int horizons[3] = { 1, 8, 15 };
                for (int at = 0; at < 3; at++) {
                    int h = horizons[at];
                    Mat x = lp_regressions_x(&design, model, h), targets = lp_regressions_targets(&design, h);
                    const int m = x.r;
                    int *counts = malloc((size_t)m * sizeof(int)), *rows = malloc((size_t)m * sizeof(int));
                    double gram[41 * 41], cross[41 * 5], scale_buffer[41];
                    mreal beta[41 * 5], gathered[41 * 5];
                    double scale = 0;
                    for (int i = 0; i < n * K; i++) scale = fmax(scale, fabs(fit->beta[model][h - 1][i]));
                    for (int i = 0; i < m; i++) counts[i] = 1;
                    int status = lp_regressions_weighted_least_squares(x, targets, counts, gram, cross, scale_buffer, beta);
                    for (int i = 0; i < n * K; i++)
                        worst_weighted = status ? INFINITY
                                                : fmax(worst_weighted, fabs((double)(beta[i] - fit->beta[model][h - 1][i])) / scale);
                    Rng rng = rng_new(20261203, (uint64_t)(c * N_RUNS + b));
                    circular_block_bootstrap_rows(&rng, m, 3, rows);
                    for (int i = 0; i < m; i++) counts[i] = 0;
                    for (int i = 0; i < m; i++) counts[rows[i]]++;
                    status = lp_regressions_weighted_least_squares(x, targets, counts, gram, cross, scale_buffer, beta);
                    Mat x_star = mat_new(m, n), y_star = mat_new(m, K);
                    for (int i = 0; i < m; i++) {
                        for (int e = 0; e < n; e++) AT(x_star, i, e) = AT(x, rows[i], e);
                        for (int k = 0; k < K; k++) AT(y_star, i, k) = AT(targets, rows[i], k);
                    }
                    status = status || lp_regressions_least_squares(x_star, y_star, 1, gathered, NULL);
                    for (int i = 0; i < n * K; i++)
                        worst_weighted = status ? INFINITY : fmax(worst_weighted, fabs((double)(beta[i] - gathered[i])) / scale);
                    mat_free(y_star);
                    mat_free(x_star);
                    free(rows);
                    free(counts);
                }
            }
            for (int a = 0; a < K; a++)
                for (int j = 0; j < K; j++) {
                    if (a == j && fit->d[a * K + j] != 1) horizon_zero_ok = 0;
                    if (j > a && fit->d[a * K + j] != 0) horizon_zero_ok = 0;
                }
            if (c == 0 && b == 0) {
                /* The control-variate draw: beta* - beta_hat against the
                   draw solved from x' W y, the linear term's first-lag rows
                   against (x'x)^-1 x' W u in long double, and the bootstrap
                   mean of the linear term against 0. */
                const int h = 8, model = LP_REGRESSIONS_NL, f = 2 * K;
                Mat x = lp_regressions_x(&design, model, h), targets = lp_regressions_targets(&design, h);
                const int m = x.r, n = x.c;
                const mreal *beta_hat = fit->beta[model][h - 1];
                int columns[10];
                for (int s = 0; s < 2; s++)
                    for (int a = 0; a < K; a++) columns[s * K + a] = lp_regressions_first_lag_column(s, a);
                int *counts = malloc((size_t)m * sizeof(int)), *rows = malloc((size_t)m * sizeof(int));
                double *residual = malloc((size_t)m * K * sizeof(double));
                double gram[41 * 41], cross[41 * 5], scale_buffer[41], rhs[41 * 10], first_rows[10 * 41];
                double linear[10 * 5], sum[10 * 5] = { 0 }, sum_squares[10 * 5] = { 0 };
                mreal beta[41 * 5], delta[41 * 5];
                for (int t = 0; t < m; t++)
                    for (int k = 0; k < K; k++) {
                        double fitted = 0;
                        for (int e = 0; e < n; e++) fitted += (double)AT(x, t, e) * beta_hat[e * K + k];
                        residual[t * K + k] = (double)AT(targets, t, k) - fitted;
                    }
                Mat u = { m, K, K, residual };
                for (int i = 0; i < m; i++) counts[i] = 1;
                lp_regressions_weighted_least_squares(x, targets, counts, gram, cross, scale_buffer, beta);
                lp_regressions_inverse_rows(gram, scale_buffer, n, columns, f, rhs, first_rows);
                Rng rng = rng_new(20261204, 0);
                for (int draw = 0; draw < N_MEAN_DRAWS; draw++) {
                    circular_block_bootstrap_rows(&rng, m, 3, rows);
                    for (int i = 0; i < m; i++) counts[i] = 0;
                    for (int i = 0; i < m; i++) counts[rows[i]]++;
                    lp_regressions_control_variate_draw(x, u, counts, first_rows, f, gram, cross, scale_buffer, delta,
                                                        linear);
                    if (draw == 0) {
                        lp_regressions_weighted_least_squares(x, targets, counts, gram, cross, scale_buffer, beta);
                        double largest = 0, gap = 0;
                        for (int i = 0; i < n * K; i++) largest = fmax(largest, fabs(beta[i] - beta_hat[i]));
                        for (int i = 0; i < n * K; i++) gap = fmax(gap, fabs(delta[i] - (beta[i] - beta_hat[i])));
                        worst_delta = gap / largest;
                        long double inverse_rows[10 * 41], weighted[41 * 5];
                        for (int a = 0; a < n; a++)
                            for (int k = 0; k < K; k++) {
                                long double s = 0;
                                for (int t = 0; t < m; t++)
                                    s += counts[t] * (long double)AT(x, t, a) * (long double)residual[t * K + k];
                                weighted[a * K + k] = s;
                            }
                        for (int i = 0; i < f * n; i++) inverse_rows[i] = first_rows[i];
                        largest = gap = 0;
                        for (int r = 0; r < f; r++)
                            for (int k = 0; k < K; k++) {
                                long double s = 0;
                                for (int e = 0; e < n; e++) s += inverse_rows[r * n + e] * weighted[e * K + k];
                                largest = fmax(largest, fabs((double)s));
                                gap = fmax(gap, fabs(linear[r * K + k] - (double)s));
                            }
                        worst_linear = gap / largest;
                    }
                    for (int i = 0; i < f * K; i++) {
                        sum[i] += linear[i];
                        sum_squares[i] += linear[i] * linear[i];
                    }
                }
                for (int i = 0; i < f * K; i++) {
                    double mean = sum[i] / N_MEAN_DRAWS;
                    double se = sqrt((sum_squares[i] / N_MEAN_DRAWS - mean * mean) / N_MEAN_DRAWS);
                    worst_mean = fmax(worst_mean, fabs(mean) / se);
                }
                /* The rows of (x'x)^-1 against the definition: x'x times
                   them gives the unit rows. */
                double worst_inverse = 0;
                for (int r = 0; r < f; r++)
                    for (int a = 0; a < n; a++) {
                        long double s = 0;
                        for (int e = 0; e < n; e++) {
                            long double g = 0;
                            for (int t = 0; t < m; t++) g += (long double)AT(x, t, a) * AT(x, t, e);
                            s += g * first_rows[r * n + e];
                        }
                        worst_inverse = fmax(worst_inverse, fabs((double)s - (a == columns[r])));
                    }
                worst_first_rows = worst_inverse;
                free(residual);
                free(rows);
                free(counts);
            }
            n_compared++;
            lp_lin_nl_fit_free(&etal);
            lp_regressions_design_free(&design);
            mat_free(fz);
            mat_free(switching);
            mat_free(y);
            mat_free(block[b]);
        }
        free(records);
    }

    fprintf(report, "lp_regressions_correctness: %d stored runs (runs 0 to 9 of cop_0001 and cop_0500)\n\n", n_compared);
    check(report, worst_lambda < 1e-10, "lambda equals the stored fit's, relative", worst_lambda);
    check(report, worst_gram < 1e-12, "x'x / m of every horizon against the long double reference", worst_gram);
    check(report, worst_d < 1e-10, "d against the long double reference, absolute", worst_d);
    check(report, worst_response < 1e-9, "responses against the long double reference", worst_response);
    check(report, worst_etal < 1e-9, "responses against et_al's lp_lin_and_nl_causal", worst_etal);
    check(report, horizon_zero_ok, "horizon 0 is d, unit diagonal, zero upper triangle", 0);
    check(report, worst_weighted < 1e-9, "count-weighted solve against the fit and against a gathered block draw",
          worst_weighted);
    check(report, worst_first_rows < 1e-10, "rows of (x'x)^-1: x'x times them against the unit rows", worst_first_rows);
    check(report, worst_delta < 1e-9, "beta* - beta_hat from x' W u against the draw solved from x' W y",
          worst_delta);
    check(report, worst_linear < 1e-10, "first-lag rows of L* - beta_hat against (x'x)^-1 x' W u in long double",
          worst_linear);
    check(report, worst_mean < 5,
          "bootstrap mean of the first-lag rows of L* - beta_hat, largest |mean| / standard error", worst_mean);
    fprintf(report, "\n%s\n", failures ? "FAILED" : "all passed");
    fclose(report);
    free(etal_response);
    free(ref_response);
    free(beta_real);
    free(ref_gram);
    free(ref_beta);
    free(fit);
    printf("lp_regressions_correctness: %s, report in %s\n", failures ? "FAILED" : "passed", REPORT);
    return failures ? 1 : 0;
}
