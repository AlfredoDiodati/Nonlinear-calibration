/*
The benchmark bootstrap of docs/bias_expansion_requirements.md, Section 6, as
the document states it: every horizon on the same rows and one circular block
bootstrap draw of the lag vectors shared by all horizons, with the control
variate (6.1)-(6.2) and the stopping rule of montecarlo/lp_benchmark_bias.c
(draws from 500 in steps of 500 until every entry's Monte Carlo standard error
is at most 0.01 times its standard deviation over the draws). That program
bootstraps each horizon on all its own rows; this one checks and times the
alternative on the same benchmarks.

Benchmarks: runs 0 to 15 of cop_0001 (397 fitted periods), the linear and the
state-dependent projection, 16 side by side on every hardware thread, seeds as
in montecarlo/lp_benchmark_bias.c. Common rows: t = p .. N - hor, 379 of them,
the rows of horizon 15 (montecarlo/lp_regressions.h); the coefficients of all
15 horizons are one least squares solve of the 75 target columns on them; d
from the linear horizon-1 columns on the same rows. The block length is the
median Politis-White length of the first-lag gradient series of every
horizon over the common rows.

Each draw computes only the rows of beta* - beta_d and of L* - beta_d of the
first-lag coefficients, the ones the responses read, from x' W x and the
residuals u of the data fit (montecarlo/lp_regressions.h,
lp_regressions_control_variate_first_rows): x' W y, 75 columns, is never
formed, and nothing is solved for the other coefficients. Against
accumulating x' W y and solving every row, with the same draws and draw
counts and the estimates within 3e-11 of the largest entry, this took 0.61
to 0.63 of the time.

Checks, on run 0 of the 16:

1. The coefficients of horizons 1, 8 and 15 against a long double reference
   solved from the normal equations on the common rows, every coefficient
   within 1e-9 of the largest of its regression; at horizon 15 also against
   the per-horizon fit of montecarlo/lp_regressions.h, whose rows are the same.
2. On one draw of the state-dependent model, block length 3,
   rng_new(20261204, 1): the first-lag rows of beta* - beta_d against the
   draw solved from x' W y, to 1e-9 of their largest entry, and those of
   L* - beta_d against (x'x)^-1 x' W u in long double, to 1e-10.
3. Over 4000 draws, the mean of the first-lag rows of L* - beta_d within 5
   standard errors of 0 for every entry of all 15 horizons.

Measured: per benchmark and model the block length and the draws at which the
rule stopped; the wall time of the 16 benchmarks, and from it the hours for
900,000. Writes out/studies/lp_bootstrap_common_rows_report.txt, and every
estimate to out/studies/lp_bootstrap_common_rows_bias.f64.
*/

#include "montecarlo/bias_expansion_files.h"
#include "montecarlo/block_bootstrap.h"
#include <cblas.h>

#define N_BENCHMARKS 16
#define STEP 500
#define TOLERANCE 0.01
#define MAX_DRAWS 100000
#define N_MEAN_DRAWS 4000
#define BOOTSTRAP_SEED 20261128
#define REPORT "out/studies/lp_bootstrap_common_rows_report.txt"
/* Every benchmark's estimate, both models, 800 doubles each (the linear
   model's 400 followed by unused room), for comparing two builds byte for
   byte. */
#define BIAS_OUTPUT "out/studies/lp_bootstrap_common_rows_bias.f64"
#define Q LP_REGRESSIONS_N_TARGETS
#define NMAX LP_REGRESSIONS_MAX_REGRESSORS

typedef mreal Coefficients[LP_REGRESSIONS_MAX_REGRESSORS * LP_REGRESSIONS_K];

/* The common rows of one benchmark: views into its design. */
typedef struct {
    Mat x[LP_REGRESSIONS_N_MODELS], targets;
    mreal beta[LP_REGRESSIONS_N_MODELS][NMAX * Q];
    mreal d[LP_REGRESSIONS_K * LP_REGRESSIONS_K];
    double response[LP_REGRESSIONS_N_MODELS][2 * LP_REGRESSIONS_RESPONSE_DIM];
} CommonFit;

/* The coefficients of every horizon, n x 75 with column (h - 1) K + k, as the
   per-horizon blocks lp_regressions_responses reads. */
static void split_horizons(const mreal *beta, int n, Coefficients *out) {
    const int K = LP_REGRESSIONS_K;
    for (int h = 1; h <= LP_REGRESSIONS_HOR; h++)
        for (int c = 0; c < n; c++)
            for (int k = 0; k < K; k++) out[h - 1][c * K + k] = beta[c * Q + (h - 1) * K + k];
}

static int common_fit(const LpRegressionsDesign *design, CommonFit *fit) {
    const int hor = LP_REGRESSIONS_HOR, K = LP_REGRESSIONS_K;
    const int m = lp_regressions_rows(design, hor);
    fit->targets = mat_slice(design->targets, 0, m, 0, Q);
    Coefficients split[LP_REGRESSIONS_HOR];
    for (int model = 0; model < LP_REGRESSIONS_N_MODELS; model++) {
        fit->x[model] = lp_regressions_x(design, model, hor);
        if (lp_regressions_least_squares(fit->x[model], fit->targets, 1, fit->beta[model], NULL)) return 1;
    }
    mreal beta_1[NMAX * LP_REGRESSIONS_K];
    const int n_lin = fit->x[LP_REGRESSIONS_LIN].c;
    for (int c = 0; c < n_lin; c++)
        for (int k = 0; k < K; k++) beta_1[c * K + k] = fit->beta[LP_REGRESSIONS_LIN][c * Q + k];
    if (lp_regressions_shock_matrix(fit->x[LP_REGRESSIONS_LIN], mat_slice(fit->targets, 0, m, 0, K), beta_1, fit->d))
        return 1;
    for (int model = 0; model < LP_REGRESSIONS_N_MODELS; model++) {
        split_horizons(fit->beta[model], fit->x[model].c, split);
        lp_regressions_responses(model, (const Coefficients *)split, fit->d, fit->response[model]);
    }
    return 0;
}

static int block_length(int model, const CommonFit *fit, double *residual, double *z, int *lengths) {
    const int K = LP_REGRESSIONS_K;
    Mat x = fit->x[model];
    const int m = x.r, n = x.c;
    for (int t = 0; t < m; t++)
        for (int j = 0; j < Q; j++) {
            double fitted = 0;
            for (int c = 0; c < n; c++) fitted += (double)AT(x, t, c) * fit->beta[model][c * Q + j];
            residual[t * Q + j] = (double)AT(fit->targets, t, j) - fitted;
        }
    int count = 0;
    for (int h = 1; h <= LP_REGRESSIONS_HOR; h++)
        for (int k = 0; k < K; k++)
            for (int s = 0; s < lp_regressions_n_states(model); s++)
                for (int a = 0; a < K; a++) {
                    int column = lp_regressions_first_lag_column(s, a);
                    for (int t = 0; t < m; t++) z[t] = -(double)AT(x, t, column) * residual[t * Q + (h - 1) * K + k];
                    int length = politis_white_circular_block_length(z, m, m);
                    if (length > 0) lengths[count++] = length;
                }
    return count ? block_length_median(lengths, count) : 1;
}

typedef struct { int length, draws, met; } Settings;

static Settings bootstrap(int model, const CommonFit *fit, Rng *rng, double *estimate) {
    const int dim = lp_regressions_response_dim(model);
    Mat x = fit->x[model];
    const int m = x.r, n = x.c;
    double *residual = malloc((size_t)m * Q * sizeof(double)), *z = malloc((size_t)m * sizeof(double));
    int *lengths = malloc(LP_REGRESSIONS_HOR * 50 * sizeof(int));
    int *rows = malloc((size_t)m * sizeof(int)), *counts = malloc((size_t)m * sizeof(int));
    double *gram = malloc(NMAX * NMAX * sizeof(double)), *cross = malloc(NMAX * Q * sizeof(double));
    double *scale = malloc(NMAX * sizeof(double)), *score = malloc(NMAX * Q * sizeof(double));
    double *factor = malloc(NMAX * NMAX * sizeof(double)), *factor_scale = malloc(NMAX * sizeof(double));
    mreal *beta = malloc(NMAX * Q * sizeof(mreal)), *linear = malloc(NMAX * Q * sizeof(mreal));
    Coefficients *split = malloc(LP_REGRESSIONS_HOR * sizeof(Coefficients));
    Coefficients *split_linear = malloc(LP_REGRESSIONS_HOR * sizeof(Coefficients));
    double *response = malloc((size_t)dim * sizeof(double)), *response_linear = malloc((size_t)dim * sizeof(double));
    double *sum = calloc((size_t)dim, sizeof(double)), *sum_squares = calloc((size_t)dim, sizeof(double));
    double *spread_sum = calloc((size_t)dim, sizeof(double)), *spread_squares = calloc((size_t)dim, sizeof(double));
    /* block_length leaves the residuals of the data fit, m x 75, in residual. */
    Settings settings = { block_length(model, fit, residual, z, lengths), 0, 0 };
    const int K = LP_REGRESSIONS_K, f = lp_regressions_n_states(model) * K;
    int columns[2 * LP_REGRESSIONS_K];
    for (int s = 0; s < lp_regressions_n_states(model); s++)
        for (int a = 0; a < K; a++) columns[s * K + a] = lp_regressions_first_lag_column(s, a);
    Mat u = { m, Q, Q, residual };
    for (int i = 0; i < m; i++) counts[i] = 1;
    _lp_regressions_accumulate(x, x, 0, counts, gram, NULL);
    int status = _lp_regressions_factor(gram, scale, n);
    assert(status == 0);
    double first_rows[2 * LP_REGRESSIONS_K * NMAX], rhs[NMAX * 2 * LP_REGRESSIONS_K];
    lp_regressions_inverse_rows(gram, scale, n, columns, f, rhs, first_rows);
    /* a_t = first_rows x_t for every row, once. */
    double *first_x = malloc((size_t)m * f * sizeof(double));
    for (int t = 0; t < m; t++)
        for (int r = 0; r < f; r++) {
            double s = 0;
            for (int e = 0; e < n; e++) s += first_rows[r * n + e] * AT(x, t, e);
            first_x[t * f + r] = s;
        }
    double delta[2 * LP_REGRESSIONS_K * Q], linear_rows[2 * LP_REGRESSIONS_K * Q], zbuffer[NMAX * 2 * LP_REGRESSIONS_K];
    while (settings.draws < MAX_DRAWS && !settings.met) {
        for (int step = 0; step < STEP; step++) {
            do {
                circular_block_bootstrap_rows(rng, m, settings.length < m ? settings.length : m, rows);
                for (int i = 0; i < m; i++) counts[i] = 0;
                for (int i = 0; i < m; i++) counts[rows[i]]++;
                status = lp_regressions_control_variate_first_rows(x, u, counts, columns, f, first_x, gram, scale,
                                                                   zbuffer, delta, linear_rows);
            } while (status);
            for (int h = 1; h <= LP_REGRESSIONS_HOR; h++)
                for (int r = 0; r < f; r++)
                    for (int k = 0; k < K; k++) {
                        int j = (h - 1) * K + k;
                        double hat = fit->beta[model][columns[r] * Q + j];
                        split[h - 1][columns[r] * K + k] = (mreal)(hat + delta[r * Q + j]);
                        split_linear[h - 1][columns[r] * K + k] = (mreal)(hat + linear_rows[r * Q + j]);
                    }
            lp_regressions_responses(model, (const Coefficients *)split, fit->d, response);
            lp_regressions_responses(model, (const Coefficients *)split_linear, fit->d, response_linear);
            for (int i = 0; i < dim; i++) {
                double summand = response[i] - response_linear[i], spread = response[i] - fit->response[model][i];
                sum[i] += summand;
                sum_squares[i] += summand * summand;
                spread_sum[i] += spread;
                spread_squares[i] += spread * spread;
            }
        }
        settings.draws += STEP;
        settings.met = 1;
        for (int i = 0; i < dim && settings.met; i++) {
            const double B = settings.draws, mean = sum[i] / B, spread_mean = spread_sum[i] / B;
            double r2 = (sum_squares[i] - B * mean * mean) / (B - 1);
            double s2 = (spread_squares[i] - B * spread_mean * spread_mean) / (B - 1);
            settings.met = sqrt(fmax(r2, 0) / B) <= TOLERANCE * sqrt(fmax(s2, 0));
        }
    }
    for (int i = 0; i < dim; i++) estimate[i] = sum[i] / settings.draws;
    free(residual); free(z); free(lengths); free(rows); free(counts); free(gram); free(cross); free(scale);
    free(score); free(factor); free(factor_scale); free(beta); free(linear); free(split); free(split_linear);
    free(response); free(response_linear); free(sum); free(sum_squares); free(spread_sum); free(spread_squares);
    free(first_x);
    return settings;
}

/* Check 1: the reference coefficients of horizon h from the normal equations
   on the common rows, long double, Gaussian elimination with partial
   pivoting; the largest gap relative to the largest coefficient. */
static double reference_gap(int model, const CommonFit *fit, int h) {
    const int K = LP_REGRESSIONS_K;
    Mat x = fit->x[model];
    const int m = x.r, n = x.c;
    long double a[NMAX * NMAX], b[NMAX * LP_REGRESSIONS_K];
    for (int c = 0; c < n; c++) {
        for (int e = 0; e < n; e++) {
            long double s = 0;
            for (int t = 0; t < m; t++) s += (long double)AT(x, t, c) * AT(x, t, e);
            a[c * n + e] = s;
        }
        for (int k = 0; k < K; k++) {
            long double s = 0;
            for (int t = 0; t < m; t++) s += (long double)AT(x, t, c) * AT(fit->targets, t, (h - 1) * K + k);
            b[c * K + k] = s;
        }
    }
    for (int col = 0; col < n; col++) {
        int pivot = col;
        for (int r = col + 1; r < n; r++) if (fabsl(a[r * n + col]) > fabsl(a[pivot * n + col])) pivot = r;
        for (int c = 0; c < n; c++) { long double t = a[col * n + c]; a[col * n + c] = a[pivot * n + c]; a[pivot * n + c] = t; }
        for (int k = 0; k < K; k++) { long double t = b[col * K + k]; b[col * K + k] = b[pivot * K + k]; b[pivot * K + k] = t; }
        for (int r = col + 1; r < n; r++) {
            long double f = a[r * n + col] / a[col * n + col];
            for (int c = col; c < n; c++) a[r * n + c] -= f * a[col * n + c];
            for (int k = 0; k < K; k++) b[r * K + k] -= f * b[col * K + k];
        }
    }
    for (int r = n - 1; r >= 0; r--)
        for (int k = 0; k < K; k++) {
            long double s = b[r * K + k];
            for (int c = r + 1; c < n; c++) s -= a[r * n + c] * b[c * K + k];
            b[r * K + k] = s / a[r * n + r];
        }
    double scale = 0, gap = 0;
    for (int i = 0; i < n * K; i++) scale = fmax(scale, fabsl(b[i]));
    for (int c = 0; c < n; c++)
        for (int k = 0; k < K; k++)
            gap = fmax(gap, fabs((double)(fit->beta[model][c * Q + (h - 1) * K + k] - b[c * K + k])));
    return gap / scale;
}

int main(void) {
    openblas_set_num_threads(1);
    mkdir("out/studies", 0755);
    int n_listed = 0;
    LpSample *samples = lp_list_samples(LP_FIT_DIR_DEFAULT, &n_listed);
    const int n_benchmark_runs = lp_count_replicates(LP_INPUT_DIR_DEFAULT, samples[0].name) - REFERENCE_RUNS;
    char dir[560];
    snprintf(dir, sizeof dir, "%s/%s", LP_INPUT_DIR_DEFAULT, samples[0].name);
    Mat stored[N_BENCHMARKS];
    for (int batch = 0; batch * ABM_SYSTEM_BATCH < N_BENCHMARKS; batch++) {
        Mat block[ABM_SYSTEM_BATCH];
        int replicate[ABM_SYSTEM_BATCH];
        int count = abm_system_read_batch(dir, batch, block, replicate);
        for (int b = 0; b < count; b++) {
            if (replicate[b] < N_BENCHMARKS) stored[replicate[b]] = block[b];
            else mat_free(block[b]);
        }
    }
    FILE *report = fopen(REPORT, "w");
    assert(report);
    fprintf(report, "Benchmark bootstrap on common rows with one draw shared by all horizons, control variate (6.2),\n"
                    "stopping rule 0.01 s, runs 0 to %d of %s.\n\n", N_BENCHMARKS - 1, samples[0].name);

    /* The checks, on run 0. */
    {
        Mat y, switching, fz;
        double lambda;
        lp_system_from_stored(stored[0], &y, &switching);
        int ok = lp_regressions_weight(y, switching, &fz, &lambda);
        assert(ok);
        LpRegressionsDesign design = lp_regressions_design(y, fz);
        CommonFit *fit = malloc(sizeof(CommonFit));
        LpRegressionsFit *per_horizon = malloc(sizeof(LpRegressionsFit));
        ok = common_fit(&design, fit) == 0;
        assert(ok);
        lp_regressions_fit_design(&design, 1, per_horizon);
        double worst_reference = 0, worst_horizon_15 = 0;
        const int K = LP_REGRESSIONS_K, horizons[3] = { 1, 8, 15 };
        for (int model = 0; model < LP_REGRESSIONS_N_MODELS; model++) {
            for (int i = 0; i < 3; i++) worst_reference = fmax(worst_reference, reference_gap(model, fit, horizons[i]));
            int n = fit->x[model].c;
            double scale = 0;
            for (int i = 0; i < n * K; i++) scale = fmax(scale, fabs(per_horizon->beta[model][14][i]));
            for (int c = 0; c < n; c++)
                for (int k = 0; k < K; k++)
                    worst_horizon_15 = fmax(worst_horizon_15, fabs((double)(fit->beta[model][c * Q + 14 * K + k]
                                                                            - per_horizon->beta[model][14][c * K + k])) / scale);
        }
        fprintf(report, "%s  coefficients of horizons 1, 8, 15 against the long double reference (measured %.3e)\n",
                worst_reference < 1e-9 ? "pass" : "FAIL", worst_reference);
        fprintf(report, "%s  horizon 15 against the per-horizon fit on the same rows (measured %.3e)\n",
                worst_horizon_15 < 1e-9 ? "pass" : "FAIL", worst_horizon_15);

        /* Checks 2 and 3 on the state-dependent model:
           lp_regressions_control_variate_first_rows against the full
           computation on one draw, and the bootstrap mean of its linear rows
           against 0. */
        const int model = LP_REGRESSIONS_NL, f = 2 * K;
        Mat x = fit->x[model];
        const int m = x.r, n = x.c;
        int columns[2 * LP_REGRESSIONS_K];
        for (int s = 0; s < 2; s++)
            for (int a = 0; a < K; a++) columns[s * K + a] = lp_regressions_first_lag_column(s, a);
        int *counts = malloc((size_t)m * sizeof(int)), *rows = malloc((size_t)m * sizeof(int));
        double *residual = malloc((size_t)m * Q * sizeof(double)), *first_x = malloc((size_t)m * f * sizeof(double));
        double *gram = malloc(NMAX * NMAX * sizeof(double)), *cross = malloc(NMAX * Q * sizeof(double));
        double *scale = malloc(NMAX * sizeof(double)), *rhs = malloc(NMAX * f * sizeof(double));
        double *first_rows = malloc((size_t)f * NMAX * sizeof(double)), *z = malloc(NMAX * f * sizeof(double));
        double *delta = malloc((size_t)f * Q * sizeof(double)), *linear = malloc((size_t)f * Q * sizeof(double));
        double *sum = calloc((size_t)f * Q, sizeof(double)), *sum_squares = calloc((size_t)f * Q, sizeof(double));
        mreal *beta = malloc(NMAX * Q * sizeof(mreal));
        assert(m > 0 && counts && rows && residual && first_x);
        for (int t = 0; t < m; t++)
            for (int j = 0; j < Q; j++) {
                double fitted = 0;
                for (int e = 0; e < n; e++) fitted += (double)AT(x, t, e) * fit->beta[model][e * Q + j];
                residual[t * Q + j] = (double)AT(fit->targets, t, j) - fitted;
            }
        Mat u = { m, Q, Q, residual };
        for (int i = 0; i < m; i++) counts[i] = 1;
        lp_regressions_weighted_least_squares(x, fit->targets, counts, gram, cross, scale, beta);
        lp_regressions_inverse_rows(gram, scale, n, columns, f, rhs, first_rows);
        for (int t = 0; t < m; t++)
            for (int r = 0; r < f; r++) {
                double s = 0;
                for (int e = 0; e < n; e++) s += first_rows[r * n + e] * AT(x, t, e);
                first_x[t * f + r] = s;
            }
        Rng rng = rng_new(20261204, 1);
        double worst_delta = 0, worst_linear = 0, worst_mean = 0;
        for (int draw = 0; draw < N_MEAN_DRAWS; draw++) {
            circular_block_bootstrap_rows(&rng, m, 3, rows);
            for (int i = 0; i < m; i++) counts[i] = 0;
            for (int i = 0; i < m; i++) counts[rows[i]]++;
            lp_regressions_control_variate_first_rows(x, u, counts, columns, f, first_x, gram, scale, z, delta,
                                                      linear);
            if (draw == 0) {
                lp_regressions_weighted_least_squares(x, fit->targets, counts, gram, cross, scale, beta);
                double largest = 0, gap = 0;
                for (int r = 0; r < f; r++)
                    for (int j = 0; j < Q; j++) {
                        double expected = beta[columns[r] * Q + j] - fit->beta[model][columns[r] * Q + j];
                        largest = fmax(largest, fabs(expected));
                        gap = fmax(gap, fabs(delta[r * Q + j] - expected));
                    }
                worst_delta = gap / largest;
                largest = gap = 0;
                for (int r = 0; r < f; r++)
                    for (int j = 0; j < Q; j++) {
                        long double s = 0;
                        for (int t = 0; t < m; t++) {
                            long double a = 0;
                            for (int e = 0; e < n; e++) a += (long double)first_rows[r * n + e] * AT(x, t, e);
                            s += counts[t] * a * (long double)residual[t * Q + j];
                        }
                        largest = fmax(largest, fabs((double)s));
                        gap = fmax(gap, fabs(linear[r * Q + j] - (double)s));
                    }
                worst_linear = gap / largest;
            }
            for (int i = 0; i < f * Q; i++) {
                sum[i] += linear[i];
                sum_squares[i] += linear[i] * linear[i];
            }
        }
        for (int i = 0; i < f * Q; i++) {
            double mean = sum[i] / N_MEAN_DRAWS;
            worst_mean = fmax(worst_mean, fabs(mean) / sqrt((sum_squares[i] / N_MEAN_DRAWS - mean * mean) / N_MEAN_DRAWS));
        }
        fprintf(report, "%s  first-lag rows of beta* - beta_d against the draw solved from x' W y (measured %.3e)\n",
                worst_delta < 1e-9 ? "pass" : "FAIL", worst_delta);
        fprintf(report, "%s  first-lag rows of L* - beta_d against (x'x)^-1 x' W u in long double (measured %.3e)\n",
                worst_linear < 1e-10 ? "pass" : "FAIL", worst_linear);
        fprintf(report, "%s  their mean over %d draws, largest |mean| / standard error over %d entries "
                        "(measured %.2f)\n\n", worst_mean < 5 ? "pass" : "FAIL", N_MEAN_DRAWS, f * Q, worst_mean);
        free(counts); free(rows); free(residual); free(first_x); free(gram); free(cross); free(scale); free(rhs);
        free(first_rows); free(z); free(delta); free(linear); free(sum); free(sum_squares); free(beta);
        free(per_horizon);
        free(fit);
        lp_regressions_design_free(&design);
        mat_free(fz);
        mat_free(switching);
        mat_free(y);
    }

    Settings settings[N_BENCHMARKS][LP_REGRESSIONS_N_MODELS];
    static double estimate[N_BENCHMARKS][LP_REGRESSIONS_N_MODELS][2 * LP_REGRESSIONS_RESPONSE_DIM];
    double started = omp_get_wtime();
    #pragma omp parallel for schedule(dynamic, 1) num_threads(omp_get_num_procs())
    for (int run = 0; run < N_BENCHMARKS; run++) {
        Mat y, switching, fz;
        double lambda;
        lp_system_from_stored(stored[run], &y, &switching);
        int ok = lp_regressions_weight(y, switching, &fz, &lambda);
        assert(ok);
        LpRegressionsDesign design = lp_regressions_design(y, fz);
        CommonFit *fit = malloc(sizeof(CommonFit));
        ok = common_fit(&design, fit) == 0;
        assert(ok);
        (void)ok;
        for (int model = 0; model < LP_REGRESSIONS_N_MODELS; model++) {
            Rng rng = rng_new(BOOTSTRAP_SEED, ((uint64_t)samples[0].index * n_benchmark_runs + run)
                                                  * LP_REGRESSIONS_N_MODELS + model);
            settings[run][model] = bootstrap(model, fit, &rng, estimate[run][model]);
        }
        free(fit);
        lp_regressions_design_free(&design);
        mat_free(fz);
        mat_free(switching);
        mat_free(y);
    }
    double elapsed = omp_get_wtime() - started;
    for (int model = 0; model < LP_REGRESSIONS_N_MODELS; model++) {
        fprintf(report, "%s, block length and draws until the rule stopped, per benchmark:\n",
                model_label[bias_expansion_cache_model[model]]);
        for (int run = 0; run < N_BENCHMARKS; run++)
            fprintf(report, " %d:%d%s", settings[run][model].length, settings[run][model].draws,
                    settings[run][model].met ? "" : "(not met)");
        fprintf(report, "\n");
    }
    fprintf(report, "\nwall time for the %d benchmarks on %d threads: %.2f s, %.3f s per benchmark, %.1f h for 900,000\n",
            N_BENCHMARKS, omp_get_num_procs(), elapsed, elapsed / N_BENCHMARKS, elapsed / N_BENCHMARKS * 900000 / 3600);
    fclose(report);
    FILE *bias_file = fopen(BIAS_OUTPUT, "wb");
    assert(bias_file);
    size_t written = fwrite(estimate, sizeof estimate, 1, bias_file);
    assert(written == 1);
    (void)written;
    fclose(bias_file);
    for (int run = 0; run < N_BENCHMARKS; run++) mat_free(stored[run]);
    lp_free_samples(samples, n_listed);
    fprintf(stderr, "wrote %s\n", REPORT);
    return 0;
}
