#ifndef MONTECARLO_LP_REGRESSIONS_H
#define MONTECARLO_LP_REGRESSIONS_H

/*
The regressions of every horizon of the linear and the state-dependent local
projections of applications/lp_system.h (4 lags, horizons 1 to 15, unit shocks
with recursive ordering, the state weight from the causal HP cycle at the
lambda estimated on the run's own switching series), solved again to obtain
what the stored fits do not keep: every coefficient of every equation and
x'x / m of every horizon, which the bias of docs/bias_expansion_requirements.md,
Section 5, is computed from. The estimator is et_al's lp_lin_and_nl_causal:
horizon h regresses y at t + h - 1 on the lags at t over every t for which the
target exists, t = p .. N - h, so N - p - h + 1 rows, 393 down to 379 for the
397 fitted periods of a 400-period run; d comes from the linear horizon-1
regression, the VAR(p).

Regressors, in et_al's column order:

  linear           intercept, then all first lags, all second lags, ...
                   (1 + K p = 21 columns)
  state-dependent  intercept, the lags times 1 - F_t (state 1), the lags
                   times F_t (state 2), F_t the weight et_al's lp_nl_causal
                   uses at t (its fz, already lagged one period)
                   (1 + 2 K p = 41 columns)

The rows of every horizon are the leading rows of one design over
t = p .. N - 1: horizon h uses its first N - p - h + 1 rows and the target
block of columns (h - 1) K .. h K - 1.

d is the unit-scaled Cholesky factor of the residual covariance of the linear
horizon-1 regression, divisor its number of rows: column j of the factor
divided by its diagonal entry. The response of variable k to shock j at
horizon h >= 1 is row k of horizon h's first-lag block times column j of d,
and d itself at horizon 0. Layout of each K x (hor + 1) x K block: entry
(k (hor + 1) + h) K + j, as the response caches of montecarlo/response_cache.h
hold et_al's responses; the state-dependent vector is state 1's block followed
by state 2's.

Least squares through the normal equations of the design with its columns
scaled to unit norm, a Cholesky factor of them and one step of iterative
refinement. tests/lp_regressions_correctness.c measures it against a long
double reference and against et_al.
*/

#include "applications/lp_system.h"
#include <et_al./linalg/solver.h>
#include <math.h>

#define LP_REGRESSIONS_K LP_SYSTEM_K
#define LP_REGRESSIONS_P LP_SYSTEM_LAGS
#define LP_REGRESSIONS_HOR LP_SYSTEM_HOR
#define LP_REGRESSIONS_N_TARGETS (LP_REGRESSIONS_K * LP_REGRESSIONS_HOR)
#define LP_REGRESSIONS_RESPONSE_DIM (LP_REGRESSIONS_K * (LP_REGRESSIONS_HOR + 1) * LP_REGRESSIONS_K)
#define LP_REGRESSIONS_MAX_REGRESSORS (1 + 2 * LP_REGRESSIONS_K * LP_REGRESSIONS_P)

enum { LP_REGRESSIONS_LIN, LP_REGRESSIONS_NL, LP_REGRESSIONS_N_MODELS };

static inline int lp_regressions_n_regressors(int model) {
    return model == LP_REGRESSIONS_LIN ? 1 + LP_REGRESSIONS_K * LP_REGRESSIONS_P
                                       : 1 + 2 * LP_REGRESSIONS_K * LP_REGRESSIONS_P;
}

/* Entries of a model's response vector: 400 linear, 800 state-dependent. */
static inline int lp_regressions_response_dim(int model) {
    return model == LP_REGRESSIONS_LIN ? LP_REGRESSIONS_RESPONSE_DIM : 2 * LP_REGRESSIONS_RESPONSE_DIM;
}

/* The number of state blocks whose first lags make responses. */
static inline int lp_regressions_n_states(int model) { return model == LP_REGRESSIONS_LIN ? 1 : 2; }

/* The column of the first lag of variable m in state block s (0 for the
   linear model). */
static inline int lp_regressions_first_lag_column(int state, int m) {
    return 1 + state * LP_REGRESSIONS_K * LP_REGRESSIONS_P + m;
}

/* Entry of the response of variable k at horizon h to shock j in state block
   s of the response vector. */
static inline int lp_regressions_response_index(int state, int k, int h, int j) {
    return state * LP_REGRESSIONS_RESPONSE_DIM + (k * (LP_REGRESSIONS_HOR + 1) + h) * LP_REGRESSIONS_K + j;
}

/*
The design of one fitted series. y is K x N, fz N x 1, et_al's weight at each
period. Rows are t = p .. N - 1: x_lin is (N - p) x 21, x_nl (N - p) x 41,
targets (N - p) x 75 with column (h - 1) K + k holding y_k at t + h - 1, NaN
where that period is past the sample.
*/
typedef struct {
    int n_rows;
    Mat x_lin, x_nl, targets;
} LpRegressionsDesign;

/* Rows of horizon h's regression. */
static inline int lp_regressions_rows(const LpRegressionsDesign *design, int h) { return design->n_rows - h + 1; }

/* Horizon h's regressors and targets, views into the design. */
static inline Mat lp_regressions_x(const LpRegressionsDesign *design, int model, int h) {
    Mat x = model == LP_REGRESSIONS_LIN ? design->x_lin : design->x_nl;
    return mat_slice(x, 0, lp_regressions_rows(design, h), 0, x.c);
}

static inline Mat lp_regressions_targets(const LpRegressionsDesign *design, int h) {
    return mat_slice(design->targets, 0, lp_regressions_rows(design, h), (h - 1) * LP_REGRESSIONS_K,
                     h * LP_REGRESSIONS_K);
}

static inline LpRegressionsDesign lp_regressions_design(Mat y, Mat fz) {
    const int K = LP_REGRESSIONS_K, p = LP_REGRESSIONS_P, hor = LP_REGRESSIONS_HOR, N = y.c;
    assert(y.r == K && fz.r == N && "lp_regressions: y or fz has the wrong shape");
    LpRegressionsDesign design;
    design.n_rows = N - p;
    assert(design.n_rows - hor + 1 >= LP_REGRESSIONS_MAX_REGRESSORS && "lp_regressions: fewer rows than regressors");
    const int n_lin = lp_regressions_n_regressors(LP_REGRESSIONS_LIN);
    design.x_lin = mat_new(design.n_rows, n_lin);
    design.x_nl = mat_new(design.n_rows, lp_regressions_n_regressors(LP_REGRESSIONS_NL));
    design.targets = mat_new(design.n_rows, LP_REGRESSIONS_N_TARGETS);
    for (int i = 0; i < design.n_rows; i++) {
        int t = i + p;
        AT(design.x_lin, i, 0) = 1;
        for (int lag = 1; lag <= p; lag++)
            for (int m = 0; m < K; m++) AT(design.x_lin, i, 1 + (lag - 1) * K + m) = AT(y, m, t - lag);
        mreal weight = AT(fz, t, 0);
        AT(design.x_nl, i, 0) = 1;
        for (int c = 1; c < n_lin; c++) {
            AT(design.x_nl, i, c) = (1 - weight) * AT(design.x_lin, i, c);
            AT(design.x_nl, i, K * p + c) = weight * AT(design.x_lin, i, c);
        }
        for (int h = 1; h <= hor; h++)
            for (int k = 0; k < K; k++)
                AT(design.targets, i, (h - 1) * K + k) = t + h - 1 < N ? AT(y, k, t + h - 1) : (mreal)NAN;
    }
    return design;
}

static inline void lp_regressions_design_free(LpRegressionsDesign *design) {
    mat_free(design->x_lin);
    mat_free(design->x_nl);
    mat_free(design->targets);
    *design = (LpRegressionsDesign){0};
}

/*
Least squares of every column of targets (m x q) on x (m x n), either of
which may be a view: beta (n x q, row-major) receives the coefficients and,
when gram is not NULL, gram (n x n) receives x'x / m, the Jacobian of the
least squares estimating equation s_T(beta) = (1/m) sum_t x_t (x_t' beta - y_t).
refine 1 takes one step of iterative refinement. Returns 0, or the 1-based
index of the first column at which the Cholesky factor of the scaled normal
equations was rejected, in which case nothing is written.
*/
static inline int lp_regressions_least_squares(Mat x, Mat targets, int refine, mreal *beta, mreal *gram) {
    const int m = x.r, n = x.c, q = targets.c;
    assert(targets.r == m && n <= LP_REGRESSIONS_MAX_REGRESSORS && "lp_regressions: shapes");
    double scale[LP_REGRESSIONS_MAX_REGRESSORS];
    for (int c = 0; c < n; c++) {
        double sum = 0;
        for (int i = 0; i < m; i++) sum += (double)AT(x, i, c) * AT(x, i, c);
        scale[c] = sum > 0 ? 1 / sqrt(sum) : 1;
    }
    Mat a = mat_new(m, n);
    for (int i = 0; i < m; i++)
        for (int c = 0; c < n; c++) AT(a, i, c) = AT(x, i, c) * (mreal)scale[c];
    Mat normal = mat_new(n, n);
    mat_gemm(1, 0, n, n, m, 1, a.d, a.stride, a.d, a.stride, 0, normal.d, normal.stride);
    int status = 0;
    Mat factor = mat_chol(normal, &status);
    if (status) {
        mat_free(normal);
        mat_free(a);
        return status;
    }
    Mat right = mat_new(n, q);
    mat_gemm(1, 0, n, q, m, 1, a.d, a.stride, targets.d, targets.stride, 0, right.d, right.stride);
    Mat half = mat_triangular_solve(factor, right, 'L', 'N', 'N');
    Mat z = mat_triangular_solve(factor, half, 'L', 'T', 'N');
    mat_free(half);
    if (refine) {
        Mat residual = mat_new(m, q);
        for (int i = 0; i < m; i++)
            for (int j = 0; j < q; j++) AT(residual, i, j) = AT(targets, i, j);
        mat_gemm(0, 0, m, q, n, -1, a.d, a.stride, z.d, z.stride, 1, residual.d, residual.stride);
        mat_gemm(1, 0, n, q, m, 1, a.d, a.stride, residual.d, residual.stride, 0, right.d, right.stride);
        Mat half_correction = mat_triangular_solve(factor, right, 'L', 'N', 'N');
        Mat correction = mat_triangular_solve(factor, half_correction, 'L', 'T', 'N');
        for (int i = 0; i < n * q; i++) z.d[i] += correction.d[i];
        mat_free(correction);
        mat_free(half_correction);
        mat_free(residual);
    }
    for (int c = 0; c < n; c++)
        for (int j = 0; j < q; j++) beta[c * q + j] = AT(z, c, j) * (mreal)scale[c];
    if (gram)
        for (int c = 0; c < n; c++)
            for (int e = 0; e < n; e++)
                gram[c * n + e] = (mreal)((double)AT(normal, c, e) / (scale[c] * scale[e]) / m);
    mat_free(z);
    mat_free(right);
    mat_free(factor);
    mat_free(normal);
    mat_free(a);
    return status;
}

/*
d from the linear horizon-1 coefficients beta_1 (21 x K) on horizon 1's rows:
residuals, their covariance with divisor the number of rows, its Cholesky
factor P and d[m][j] = P[m][j] / P[j][j], K x K row-major into d. Returns 0,
or nonzero when the covariance has no Cholesky factor.
*/
static inline int lp_regressions_shock_matrix(Mat x, Mat targets, const mreal *beta_1, mreal *d) {
    const int K = LP_REGRESSIONS_K, m = x.r, n = x.c;
    Mat residual = mat_new(m, K);
    for (int i = 0; i < m; i++)
        for (int k = 0; k < K; k++) {
            double fitted = 0;
            for (int c = 0; c < n; c++) fitted += (double)AT(x, i, c) * beta_1[c * K + k];
            AT(residual, i, k) = (mreal)((double)AT(targets, i, k) - fitted);
        }
    Mat sigma = mat_new(K, K);
    mat_gemm(1, 0, K, K, m, (mreal)(1.0 / m), residual.d, residual.stride, residual.d, residual.stride, 0, sigma.d,
             sigma.stride);
    int status = 0;
    Mat factor = mat_chol(sigma, &status);
    if (!status)
        for (int a = 0; a < K; a++)
            for (int j = 0; j < K; j++) d[a * K + j] = AT(factor, a, j) / AT(factor, j, j);
    mat_free(factor);
    mat_free(sigma);
    mat_free(residual);
    return status;
}

/*
What one fitted run gives, per model and horizon h = 1..15 (index h - 1): the
coefficients (n x K) and x'x / m (n x n), then d and both response vectors.
status is 0 when every solve and d succeeded; the fields are not meaningful
otherwise.
*/
typedef struct {
    int status;
    mreal beta[LP_REGRESSIONS_N_MODELS][LP_REGRESSIONS_HOR][LP_REGRESSIONS_MAX_REGRESSORS * LP_REGRESSIONS_K];
    mreal gram[LP_REGRESSIONS_N_MODELS][LP_REGRESSIONS_HOR]
              [LP_REGRESSIONS_MAX_REGRESSORS * LP_REGRESSIONS_MAX_REGRESSORS];
    mreal d[LP_REGRESSIONS_K * LP_REGRESSIONS_K];
    double response[LP_REGRESSIONS_N_MODELS][2 * LP_REGRESSIONS_RESPONSE_DIM];
} LpRegressionsFit;

/*
A model's response vector from the coefficients of every horizon and d,
lp_regressions_response_dim(model) entries into out. The responses are linear
in the first-lag coefficients with d held as given, which is how the bias of
montecarlo/least_squares_bias.h is carried to the responses.
*/
static inline void lp_regressions_responses(int model, const mreal (*beta)[LP_REGRESSIONS_MAX_REGRESSORS * LP_REGRESSIONS_K],
                                            const mreal *d, double *out) {
    const int K = LP_REGRESSIONS_K, hor = LP_REGRESSIONS_HOR;
    for (int s = 0; s < lp_regressions_n_states(model); s++)
        for (int k = 0; k < K; k++)
            for (int j = 0; j < K; j++) {
                out[lp_regressions_response_index(s, k, 0, j)] = d[k * K + j];
                for (int h = 1; h <= hor; h++) {
                    double sum = 0;
                    for (int m = 0; m < K; m++)
                        sum += (double)beta[h - 1][lp_regressions_first_lag_column(s, m) * K + k] * d[m * K + j];
                    out[lp_regressions_response_index(s, k, h, j)] = sum;
                }
            }
}

static inline void lp_regressions_fit_design(const LpRegressionsDesign *design, int refine, LpRegressionsFit *fit) {
    fit->status = 0;
    for (int model = 0; model < LP_REGRESSIONS_N_MODELS && !fit->status; model++)
        for (int h = 1; h <= LP_REGRESSIONS_HOR && !fit->status; h++)
            fit->status = lp_regressions_least_squares(lp_regressions_x(design, model, h),
                                                       lp_regressions_targets(design, h), refine,
                                                       fit->beta[model][h - 1], fit->gram[model][h - 1]);
    if (!fit->status)
        fit->status = lp_regressions_shock_matrix(lp_regressions_x(design, LP_REGRESSIONS_LIN, 1),
                                                  lp_regressions_targets(design, 1), fit->beta[LP_REGRESSIONS_LIN][0],
                                                  fit->d);
    if (fit->status) return;
    for (int model = 0; model < LP_REGRESSIONS_N_MODELS; model++)
        lp_regressions_responses(model, (const mreal (*)[LP_REGRESSIONS_MAX_REGRESSORS * LP_REGRESSIONS_K])fit->beta[model],
                                 fit->d, fit->response[model]);
}

/*
lambda by hp_estimate on the switching series and et_al's causal weight at
that lambda, fz, which the caller must mat_free. Returns 0 when the
switching series is not finite or the weight could not be computed, with
nothing allocated in *fz.
*/
static inline int lp_regressions_weight(Mat y, Mat switching, Mat *fz, double *lambda) {
    *fz = (Mat){0};
    for (int t = 0; t < switching.r; t++)
        if (MISNAN(AT(switching, t, 0)) || MISINF(AT(switching, t, 0))) return 0;
    LpNlSpec spec = lp_system_spec();
    HpEstimate estimate = hp_estimate(switching, hp_estimate_default_options());
    spec.lambda = estimate.lambda;
    *lambda = estimate.lambda;
    LpNlFit nl = lp_nl_causal(y, switching, spec);
    int ok = nl.fz.d != NULL;
    if (ok) *fz = mat_copy(nl.fz);
    lp_nl_fit_free(&nl);
    if (!ok) return 0;
    for (int t = LP_REGRESSIONS_P; t < fz->r; t++)
        if (MISNAN(AT(*fz, t, 0)) || MISINF(AT(*fz, t, 0))) {
            mat_free(*fz);
            *fz = (Mat){0};
            return 0;
        }
    return 1;
}

/*
The normal equations' matrix gram (n x n, upper triangle filled) scaled to a
unit diagonal, its factors in scale (n), and its lower Cholesky factor
written in place. A pivot is rejected by mat_chol's rule,
pivot^2 <= mat_rank_tolerance(n) times its diagonal entry. Returns 0, or the
1-based index of a rejected pivot. A Cholesky factor and solve in
caller-owned buffers are primitives et_al lacks.
*/
static inline int _lp_regressions_factor(double *restrict gram, double *restrict scale, int n) {
    for (int a = 0; a < n; a++) scale[a] = gram[a * n + a] > 0 ? 1 / sqrt(gram[a * n + a]) : 1;
    for (int a = 0; a < n; a++)
        for (int e = a; e < n; e++) {
            gram[a * n + e] *= scale[a] * scale[e];
            gram[e * n + a] = gram[a * n + e];
        }
    const double tolerance = (double)mat_rank_tolerance(n);
    for (int k = 0; k < n; k++) {
        double diagonal = gram[k * n + k], pivot = diagonal;
        for (int l = 0; l < k; l++) pivot -= gram[k * n + l] * gram[k * n + l];
        if (!(pivot > 0 && pivot > tolerance * diagonal)) return k + 1;
        pivot = sqrt(pivot);
        gram[k * n + k] = pivot;
        for (int i = k + 1; i < n; i++) {
            double s = gram[i * n + k];
            for (int l = 0; l < k; l++) s -= gram[i * n + l] * gram[k * n + l];
            gram[i * n + k] = s / pivot;
        }
    }
    return 0;
}

/* The solution of G out = rhs for the matrix G whose scaled Cholesky factor
   and scale _lp_regressions_factor left in factor and scale, for the q
   columns of rhs (n x q, overwritten); out is n x q. */
static inline void lp_regressions_solve_factored(const double *restrict factor, const double *restrict scale, int n,
                                                 double *restrict rhs, int q, mreal *out) {
    for (int a = 0; a < n; a++)
        for (int j = 0; j < q; j++) rhs[a * q + j] *= scale[a];
    for (int a = 0; a < n; a++) {
        double *restrict r = rhs + a * q;
        for (int l = 0; l < a; l++) {
            const double f = factor[a * n + l];
            const double *restrict s = rhs + l * q;
            for (int j = 0; j < q; j++) r[j] -= f * s[j];
        }
        const double inverse = 1 / factor[a * n + a];
        for (int j = 0; j < q; j++) r[j] *= inverse;
    }
    for (int a = n - 1; a >= 0; a--) {
        double *restrict r = rhs + a * q;
        for (int l = a + 1; l < n; l++) {
            const double f = factor[l * n + a];
            const double *restrict s = rhs + l * q;
            for (int j = 0; j < q; j++) r[j] -= f * s[j];
        }
        const double inverse = 1 / factor[a * n + a];
        for (int j = 0; j < q; j++) r[j] *= inverse;
    }
    for (int a = 0; a < n; a++)
        for (int j = 0; j < q; j++) out[a * q + j] = (mreal)(rhs[a * q + j] * scale[a]);
}

/*
x' W x into gram (n x n, upper triangle) and, when q > 0, x' W y into cross
(n x q), over the rows with counts[i] > 0, W = diag(counts). x and y may be
views; y is read only when q > 0.

Four drawn rows per pass over the upper triangle, which reads and writes each
accumulator a quarter as often: with 16 benchmarks side by side a whole draw
took 0.53 of the time of one row per pass for the linear model, 0.56 for the
state-dependent one (benchmarks/lp_bootstrap_cost.c, 2026-11-28). The four
rows are copied first into local arrays, the regressors as they are and times
their counts: the accumulation then took 0.74 to 0.78 of the time of reading
them in place, with the same sums in the same order. A missing fourth row is
zero.
*/
static inline void _lp_regressions_accumulate(Mat x, Mat y, int q, const int *counts, double *restrict gram,
                                              double *restrict cross) {
    const int m = x.r, n = x.c;
    assert(n <= LP_REGRESSIONS_MAX_REGRESSORS && q <= LP_REGRESSIONS_N_TARGETS && "lp_regressions: shapes");
    for (int i = 0; i < n * n; i++) gram[i] = 0;
    for (int i = 0; i < n * q; i++) cross[i] = 0;
    double rows_x[4][LP_REGRESSIONS_MAX_REGRESSORS], rows_cx[4][LP_REGRESSIONS_MAX_REGRESSORS];
    double rows_y[4][LP_REGRESSIONS_N_TARGETS];
    int n_drawn = 0;
    for (int i = 0; i <= m; i++) {
        if (i < m && counts[i]) {
            const double c = counts[i];
            const mreal *xi = &AT(x, i, 0);
            for (int e = 0; e < n; e++) {
                rows_x[n_drawn][e] = xi[e];
                rows_cx[n_drawn][e] = c * xi[e];
            }
            if (q) {
                const mreal *yi = &AT(y, i, 0);
                for (int j = 0; j < q; j++) rows_y[n_drawn][j] = yi[j];
            }
            n_drawn++;
        }
        if (n_drawn < 4 && !(i == m && n_drawn)) continue;
        for (int r = n_drawn; r < 4; r++) {
            for (int e = 0; e < n; e++) rows_x[r][e] = rows_cx[r][e] = 0;
            for (int j = 0; j < q; j++) rows_y[r][j] = 0;
        }
        for (int a = 0; a < n; a++) {
            const double s0 = rows_cx[0][a], s1 = rows_cx[1][a], s2 = rows_cx[2][a], s3 = rows_cx[3][a];
            double *restrict g = gram + a * n, *restrict r = cross + a * q;
            for (int e = a; e < n; e++)
                g[e] += s0 * rows_x[0][e] + s1 * rows_x[1][e] + s2 * rows_x[2][e] + s3 * rows_x[3][e];
            for (int j = 0; j < q; j++)
                r[j] += s0 * rows_y[0][j] + s1 * rows_y[1][j] + s2 * rows_y[2][j] + s3 * rows_y[3][j];
        }
        n_drawn = 0;
    }
}

/*
Least squares on a bootstrap draw's rows without forming them: row i enters
the draw counts[i] times, so the draw's normal equations are
x' W x beta = x' W y with W = diag(counts), accumulated over the rows drawn at
least once, then solved in the caller's buffers, gram n x n, cross n x q and
scale n, which hold the scaled Cholesky factor of x' W x and its scale
afterwards: with 16 benchmarks of montecarlo/lp_benchmark_bias.c side by side,
gathering the rows and solving through lp_regressions_least_squares made each
draw about 8 times slower than with one. x and targets may be views.
Returns 0, or the 1-based index of a rejected pivot, with beta (n x q) holding
the coefficients otherwise.
*/
static inline int lp_regressions_weighted_least_squares(Mat x, Mat targets, const int *counts, double *gram_buffer,
                                                        double *cross_buffer, double *scale_buffer, mreal *beta) {
    const int n = x.c, q = targets.c;
    double *restrict gram = gram_buffer, *restrict cross = cross_buffer;
    _lp_regressions_accumulate(x, targets, q, counts, gram, cross);
    int status = _lp_regressions_factor(gram, scale_buffer, n);
    if (!status) lp_regressions_solve_factored(gram, scale_buffer, n, cross, q, beta);
    return status;
}

/*
The rows of (x'x)^-1 of the f coefficients listed in columns, f x n into
first_rows, from the scaled factor and scale _lp_regressions_factor left for
x'x: (x'x)^-1 is symmetric, so they are its columns, the solutions of
x'x z = e_c. rhs is n x f scratch. The linear term of the control variate,
restricted to those coefficients, is then first_rows x' W u.
*/
static inline void lp_regressions_inverse_rows(const double *factor, const double *scale, int n, const int *columns,
                                               int f, double *rhs, double *first_rows) {
    mreal solved[LP_REGRESSIONS_MAX_REGRESSORS * 2 * LP_REGRESSIONS_K];
    assert(f <= 2 * LP_REGRESSIONS_K && "lp_regressions: more listed columns than the buffer holds");
    for (int i = 0; i < n * f; i++) rhs[i] = 0;
    for (int r = 0; r < f; r++) rhs[columns[r] * f + r] = 1;
    lp_regressions_solve_factored(factor, scale, n, rhs, f, solved);
    for (int r = 0; r < f; r++)
        for (int e = 0; e < n; e++) first_rows[r * n + e] = solved[e * f + r];
}

/*
One draw of the control variate of docs/bias_expansion_requirements.md, (6.1)
and (6.2), for one regression with residuals u = y - x beta_hat of the data
fit (m x q, a view, the rows of x): since x' W y = x' W x beta_hat + x' W u,
the draw's coefficients are beta* = beta_hat + (x' W x)^-1 x' W u, and its
linear term is L* = beta_hat + (x'x)^-1 x' W u. So x' W u is accumulated in
place of x' W y and needs no subtraction afterwards.

delta (n x q) receives beta* - beta_hat. linear (f x q) receives the rows of
L* - beta_hat of the f coefficients whose rows of (x'x)^-1 are first_rows
(f x n, lp_regressions_inverse_rows): the responses read no other row. gram,
cross and scale are the caller's buffers as in
lp_regressions_weighted_least_squares. Returns 0, or the 1-based index of a
rejected pivot of x' W x.
*/
static inline int lp_regressions_control_variate_draw(Mat x, Mat residual, const int *counts, const double *first_rows,
                                                      int f, double *gram, double *cross, double *scale, mreal *delta,
                                                      double *linear) {
    const int n = x.c, q = residual.c;
    _lp_regressions_accumulate(x, residual, q, counts, gram, cross);
    for (int r = 0; r < f; r++) {
        double *restrict out = linear + r * q;
        for (int j = 0; j < q; j++) out[j] = 0;
        for (int e = 0; e < n; e++) {
            const double a = first_rows[r * n + e];
            const double *restrict s = cross + e * q;
            for (int j = 0; j < q; j++) out[j] += a * s[j];
        }
    }
    int status = _lp_regressions_factor(gram, scale, n);
    if (!status) lp_regressions_solve_factored(gram, scale, n, cross, q, delta);
    return status;
}

/*
lp_regressions_control_variate_draw for many targets, as when one draw serves
every horizon of the common rows: only the rows of beta* - beta_hat and
L* - beta_hat of the f coefficients listed in columns, the ones the responses
read, f x q each into delta and linear. With Z = (x' W x)^-1 E (E the f unit
columns of those coefficients, n x f) and v_t = Z' x_t,

    rows of beta* - beta_hat = sum_t w_t v_t u_t'
    rows of L* - beta_hat    = sum_t w_t a_t u_t',  a_t = first_rows x_t,

so x' W u (n x q) is never formed. first_x (m x f) holds a_t for every row,
computed once per series. z (n x f) is scratch. Returns 0, or the 1-based
index of a rejected pivot of x' W x.
*/
static inline int lp_regressions_control_variate_first_rows(Mat x, Mat residual, const int *counts, const int *columns,
                                                            int f, const double *first_x, double *gram, double *scale,
                                                            double *z, double *delta, double *linear) {
    const int m = x.r, n = x.c, q = residual.c;
    assert(f <= 2 * LP_REGRESSIONS_K && "lp_regressions: more listed columns than the buffer holds");
    _lp_regressions_accumulate(x, residual, 0, counts, gram, NULL);
    int status = _lp_regressions_factor(gram, scale, n);
    if (status) return status;
    mreal zf[LP_REGRESSIONS_MAX_REGRESSORS * 2 * LP_REGRESSIONS_K];
    for (int i = 0; i < n * f; i++) z[i] = 0;
    for (int r = 0; r < f; r++) z[columns[r] * f + r] = 1;
    lp_regressions_solve_factored(gram, scale, n, z, f, zf);
    for (int i = 0; i < f * q; i++) delta[i] = linear[i] = 0;
    for (int t = 0; t < m; t++) {
        if (!counts[t]) continue;
        const double c = counts[t];
        const mreal *restrict xt = &AT(x, t, 0), *restrict ut = &AT(residual, t, 0);
        double v[2 * LP_REGRESSIONS_K];
        for (int r = 0; r < f; r++) v[r] = 0;
        for (int e = 0; e < n; e++) {
            const double xe = c * xt[e];
            for (int r = 0; r < f; r++) v[r] += (double)zf[e * f + r] * xe;
        }
        for (int r = 0; r < f; r++) {
            const double vr = v[r], ar = c * first_x[t * f + r];
            double *restrict dr = delta + r * q, *restrict lr = linear + r * q;
            for (int j = 0; j < q; j++) {
                dr[j] += vr * ut[j];
                lr[j] += ar * ut[j];
            }
        }
    }
    return 0;
}

#endif /* MONTECARLO_LP_REGRESSIONS_H */
