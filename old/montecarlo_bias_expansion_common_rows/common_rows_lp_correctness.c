/*
Whether montecarlo/common_rows_lp.h estimates the linear and the
state-dependent local projections on common rows correctly.

Data: the stored runs 0 to 9 of cop_0001 and of cop_0500 in
out/dataset/abm_system/ (400 periods, 397 fitted, 379 rows), each with lambda
estimated on its own switching series and et_al's causal weight at it.

1. The lambda each run's weight uses equals the one stored for the same run
   in out/applications/abm_system_fit_lp_causal_hp_estimated_lambda/, to
   1e-10 relative, so the weight is the one the main grid's state-dependent
   model was fitted with.
2. Against a long double reference written here from the definitions, each
   horizon's regression built row by row from y and the weight and solved from
   its own normal equations by Gaussian elimination with partial pivoting:
   x'x / m to 1e-12 relative, every response within 1e-9 of the largest
   response of its (state, variable, shock) triple, d to 1e-10.
3. Against et_al: at the last horizon, h = 15, et_al's regressions of
   lp_lin_and_nl_causal use exactly the common rows, so this header's first-lag
   coefficients times et_al's d must give et_al's responses at h = 15, within
   1e-8 of the largest response of each triple, for the linear model and both
   states.
4. Horizon 0 of every response vector is d, and d has a unit diagonal and a
   zero upper triangle.
5. The count-weighted solve the bootstrap uses,
   common_rows_weighted_least_squares, with every count 1 against the fit,
   and with the counts of one circular block draw (block length 3,
   rng_new(20261203, run)) against the drawn rows gathered and solved by
   common_rows_least_squares with refinement: every coefficient within 1e-9
   of the largest coefficient of that model.

Writes out/tests/common_rows_lp_correctness_report.txt. Exits 1 on any failure.
*/

#include "montecarlo/common_rows_lp.h"
#include "montecarlo/block_bootstrap.h"
#include "applications/abm_system_lp.h"
#include <stdio.h>

#define REPORT "out/tests/common_rows_lp_correctness_report.txt"
#define ARCHIVE_DIR "out/applications/abm_system_fit_lp_causal_hp_estimated_lambda"
#define N_RUNS 10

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
    const int K = COMMON_ROWS_K, p = COMMON_ROWS_P;
    if (c == 0) return 1;
    int block = (c - 1) / (K * p), within = (c - 1) % (K * p);
    int lag = within / K + 1, m = within % K;
    long double value = AT(y, m, t - lag);
    if (model == COMMON_ROWS_LIN) return value;
    long double weight = AT(fz, t, 0);
    return block == 0 ? (1 - weight) * value : weight * value;
}

typedef struct {
    long double gram[41 * 41];
    long double beta[41 * COMMON_ROWS_N_TARGETS];
} Reference;

/* The reference coefficients of every horizon and x'x / m, rows t = p..N - hor. */
static void reference_fit(int model, Mat y, Mat fz, Reference *ref) {
    const int K = COMMON_ROWS_K, p = COMMON_ROWS_P, hor = COMMON_ROWS_HOR, N = y.c;
    const int n = common_rows_n_regressors(model), q = COMMON_ROWS_N_TARGETS;
    const int m = N - p - hor + 1;
    long double *a = malloc((size_t)n * n * sizeof(long double)), *b = malloc((size_t)n * sizeof(long double));
    for (int c = 0; c < n; c++)
        for (int e = 0; e < n; e++) {
            long double s = 0;
            for (int t = p; t <= N - hor; t++) s += regressor(model, y, fz, t, c) * regressor(model, y, fz, t, e);
            ref->gram[c * n + e] = s / m;
        }
    for (int h = 1; h <= hor; h++)
        for (int k = 0; k < K; k++) {
            for (int i = 0; i < n * n; i++) a[i] = ref->gram[i];
            for (int c = 0; c < n; c++) {
                long double s = 0;
                for (int t = p; t <= N - hor; t++) s += regressor(model, y, fz, t, c) * AT(y, k, t + h - 1);
                b[c] = s / m;
            }
            solve_long_double(a, b, n);
            for (int c = 0; c < n; c++) ref->beta[c * q + (h - 1) * K + k] = b[c];
        }
    free(a);
    free(b);
}

/* The reference d from the linear reference coefficients. */
static void reference_d(Mat y, const Reference *lin, long double *d) {
    const int K = COMMON_ROWS_K, p = COMMON_ROWS_P, hor = COMMON_ROWS_HOR, N = y.c, q = COMMON_ROWS_N_TARGETS;
    const int n = common_rows_n_regressors(COMMON_ROWS_LIN), m = N - p - hor + 1;
    long double sigma[25] = { 0 }, chol[25] = { 0 };
    for (int t = p; t <= N - hor; t++) {
        long double u[5];
        for (int k = 0; k < K; k++) {
            long double fitted = 0;
            for (int c = 0; c < n; c++) fitted += regressor(COMMON_ROWS_LIN, y, (Mat){0}, t, c) * lin->beta[c * q + k];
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

int main(void) {
    mkdir("out/tests", 0755);
    FILE *report = fopen(REPORT, "w");
    assert(report);
    const char *configurations[2] = { "cop_0001", "cop_0500" };
    const int K = COMMON_ROWS_K, hor = COMMON_ROWS_HOR, q = COMMON_ROWS_N_TARGETS;
    double worst_lambda = 0, worst_gram = 0, worst_response = 0, worst_d = 0, worst_etal = 0, worst_weighted = 0;
    int rows_ok = 1, horizon_zero_ok = 1, n_compared = 0;
    CommonRowsFit *fit = malloc(sizeof(CommonRowsFit));
    Reference *ref = malloc(sizeof(Reference));
    double *ref_response = malloc(2 * COMMON_ROWS_RESPONSE_DIM * sizeof(double));
    assert(fit && ref && ref_response);

    for (int c = 0; c < 2; c++) {
        char archive[600], dir[600];
        snprintf(archive, sizeof archive, "%s/%s.npz", ARCHIVE_DIR, configurations[c]);
        snprintf(dir, sizeof dir, "%s/%s", LP_INPUT_DIR_DEFAULT, configurations[c]);
        int n_records = 0;
        LpSystemRecord *records = lp_system_read_weighted_archive(archive, lp_system_spec(),
                                                                  lp_system_state_weight(1, 1), &n_records);
        assert(records && "common_rows_lp_correctness: the stored fits of the main grid's weight are missing");
        Mat block[ABM_SYSTEM_BATCH];
        int replicate[ABM_SYSTEM_BATCH];
        int count = abm_system_read_batch(dir, 0, block, replicate);
        assert(count == N_RUNS);
        for (int b = 0; b < count; b++) {
            Mat y, switching, fz;
            lp_system_from_stored(block[b], &y, &switching);
            double lambda;
            int ok = common_rows_weight(y, switching, &fz, &lambda);
            assert(ok);
            const LpSystemRecord *stored = NULL;
            for (int r = 0; r < n_records; r++)
                if (records[r].replicate == replicate[b]) stored = &records[r];
            assert(stored);
            double lambda_gap = fabs(lambda - stored->lambda) / fabs(stored->lambda);
            if (lambda_gap > worst_lambda) worst_lambda = lambda_gap;

            CommonRowsDesign design = common_rows_design(y, fz);
            rows_ok = rows_ok && design.n_rows == y.c - COMMON_ROWS_WINDOW + 1 && design.n_rows == 379;
            common_rows_fit_design(&design, 1, fit);
            assert(fit->status == 0);

            Reference lin_ref;
            reference_fit(COMMON_ROWS_LIN, y, fz, &lin_ref);
            long double d_ref[25];
            reference_d(y, &lin_ref, d_ref);
            for (int i = 0; i < K * K; i++) {
                double gap = fabs((double)(fit->d[i] - d_ref[i]));
                if (gap > worst_d) worst_d = gap;
            }

            LpNlSpec spec = lp_system_spec();
            spec.lambda = lambda;
            LpLinNlFit etal = lp_lin_and_nl_causal(y, switching, spec, (LpBands){0});
            assert(etal.lin.d.d && etal.nl.d.d);

            for (int model = 0; model < COMMON_ROWS_N_MODELS; model++) {
                int n = common_rows_n_regressors(model);
                if (model == COMMON_ROWS_LIN) memcpy(ref, &lin_ref, sizeof lin_ref);
                else reference_fit(model, y, fz, ref);
                double gram_scale = 0;
                for (int i = 0; i < n * n; i++) gram_scale = fmax(gram_scale, fabs((double)ref->gram[i]));
                for (int i = 0; i < n * n; i++) {
                    double gap = fabs((double)(fit->gram[model][i] - ref->gram[i])) / gram_scale;
                    if (gap > worst_gram) worst_gram = gap;
                }
                /* The reference responses use the reference d. */
                mreal beta_ref[41 * COMMON_ROWS_N_TARGETS], d_ref_real[25];
                for (int i = 0; i < n * q; i++) beta_ref[i] = (mreal)ref->beta[i];
                for (int i = 0; i < K * K; i++) d_ref_real[i] = (mreal)d_ref[i];
                common_rows_responses(model, beta_ref, d_ref_real, ref_response);
                const Tensor *etal_irf[2] = { model == COMMON_ROWS_LIN ? &etal.lin.irf_lin_mean : &etal.nl.irf_s1_mean,
                                              &etal.nl.irf_s2_mean };
                for (int s = 0; s < common_rows_n_states(model); s++)
                    for (int k = 0; k < K; k++)
                        for (int j = 0; j < K; j++) {
                            double scale = 0;
                            for (int h = 0; h <= hor; h++)
                                scale = fmax(scale, fabs(ref_response[common_rows_response_index(s, k, h, j)]));
                            for (int h = 0; h <= hor; h++) {
                                int at = common_rows_response_index(s, k, h, j);
                                double gap = fabs(fit->response[model][at] - ref_response[at]) / scale;
                                if (gap > worst_response) worst_response = gap;
                            }
                            double last = 0;
                            for (int m = 0; m < K; m++)
                                last += (double)fit->beta[model][common_rows_first_lag_column(s, m) * q + (hor - 1) * K + k]
                                        * etal.lin.d.d[m * K + j];
                            double expected = etal_irf[s]->d[(k * (hor + 1) + hor) * K + j];
                            double etal_scale = 0;
                            for (int h = 0; h <= hor; h++)
                                etal_scale = fmax(etal_scale, fabs(etal_irf[s]->d[(k * (hor + 1) + h) * K + j]));
                            double gap = fabs(last - expected) / etal_scale;
                            if (gap > worst_etal) worst_etal = gap;
                            if (fit->response[model][common_rows_response_index(s, k, 0, j)] != fit->d[k * K + j])
                                horizon_zero_ok = 0;
                        }
            }
            for (int a = 0; a < K; a++)
                for (int j = 0; j < K; j++) {
                    if (a == j && fit->d[a * K + j] != 1) horizon_zero_ok = 0;
                    if (j > a && fit->d[a * K + j] != 0) horizon_zero_ok = 0;
                }
            /* The count-weighted solve of the bootstrap: all counts 1 against
               the fit, and the counts of one circular block draw against the
               drawn rows gathered and solved with refinement. */
            {
                const int m = design.n_rows;
                int *counts = malloc((size_t)m * sizeof(int)), *rows = malloc((size_t)m * sizeof(int));
                double *gram = malloc(41 * 41 * sizeof(double)), *cross = malloc(41 * q * sizeof(double));
                double *scale = malloc(41 * sizeof(double));
                mreal *beta = malloc(41 * q * sizeof(mreal)), *gathered_beta = malloc(41 * q * sizeof(mreal));
                Rng rng = rng_new(20261203, (uint64_t)(c * N_RUNS + b));
                circular_block_bootstrap_rows(&rng, m, 3, rows);
                for (int model = 0; model < COMMON_ROWS_N_MODELS; model++) {
                    Mat x = model == COMMON_ROWS_LIN ? design.x_lin : design.x_nl;
                    int n = x.c;
                    for (int i = 0; i < m; i++) counts[i] = 1;
                    int status = common_rows_weighted_least_squares(x, design.targets, counts, gram, cross, scale, beta);
                    double scale_beta = 0;
                    for (int i = 0; i < n * q; i++) scale_beta = fmax(scale_beta, fabs(fit->beta[model][i]));
                    for (int i = 0; i < n * q && !status; i++) {
                        double gap = fabs((double)(beta[i] - fit->beta[model][i])) / scale_beta;
                        if (gap > worst_weighted) worst_weighted = gap;
                    }
                    if (status) worst_weighted = INFINITY;
                    for (int i = 0; i < m; i++) counts[i] = 0;
                    for (int i = 0; i < m; i++) counts[rows[i]]++;
                    status = common_rows_weighted_least_squares(x, design.targets, counts, gram, cross, scale, beta);
                    Mat x_star = mat_new(m, n), y_star = mat_new(m, q);
                    for (int i = 0; i < m; i++) {
                        memcpy(&AT(x_star, i, 0), &AT(x, rows[i], 0), (size_t)n * sizeof(mreal));
                        memcpy(&AT(y_star, i, 0), &AT(design.targets, rows[i], 0), (size_t)q * sizeof(mreal));
                    }
                    status = status || common_rows_least_squares(x_star, y_star, 1, gathered_beta, NULL);
                    for (int i = 0; i < n * q && !status; i++) {
                        double gap = fabs((double)(beta[i] - gathered_beta[i])) / scale_beta;
                        if (gap > worst_weighted) worst_weighted = gap;
                    }
                    if (status) worst_weighted = INFINITY;
                    mat_free(y_star);
                    mat_free(x_star);
                }
                free(gathered_beta);
                free(beta);
                free(scale);
                free(cross);
                free(gram);
                free(rows);
                free(counts);
            }
            n_compared++;
            lp_lin_nl_fit_free(&etal);
            common_rows_design_free(&design);
            mat_free(fz);
            mat_free(switching);
            mat_free(y);
            mat_free(block[b]);
        }
        free(records);
    }

    fprintf(report, "common_rows_lp_correctness: %d stored runs (runs 0 to 9 of cop_0001 and cop_0500)\n\n", n_compared);
    check(report, rows_ok, "379 rows per run, N - (p + hor) + 1", 379);
    check(report, worst_lambda < 1e-10, "lambda equals the stored fit's, relative", worst_lambda);
    check(report, worst_gram < 1e-12, "x'x / m against the long double reference, relative to its largest entry",
          worst_gram);
    check(report, worst_d < 1e-10, "d against the long double reference, absolute", worst_d);
    check(report, worst_response < 1e-9,
          "responses against the long double reference, relative to the largest of each triple", worst_response);
    check(report, worst_etal < 1e-8,
          "horizon 15 first-lag coefficients times et_al's d against et_al's responses at h = 15", worst_etal);
    check(report, horizon_zero_ok, "horizon 0 is d, unit diagonal, zero upper triangle", 0);
    check(report, worst_weighted < 1e-9,
          "count-weighted solve against the fit (counts 1) and against a gathered block draw, relative to the largest\n"
          "      coefficient", worst_weighted);
    fprintf(report, "\n%s\n", failures ? "FAILED" : "all passed");
    fclose(report);
    free(ref_response);
    free(ref);
    free(fit);
    printf("common_rows_lp_correctness: %s, report in %s\n", failures ? "FAILED" : "passed", REPORT);
    return failures ? 1 : 0;
}
