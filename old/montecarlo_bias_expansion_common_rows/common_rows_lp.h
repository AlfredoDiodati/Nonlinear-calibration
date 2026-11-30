#ifndef MONTECARLO_COMMON_ROWS_LP_H
#define MONTECARLO_COMMON_ROWS_LP_H

/*
The linear and the state-dependent local projections of applications/lp_system.h
(4 lags, horizons 1 to 15, unit shocks with recursive ordering, the state
weight from the causal HP cycle at the lambda estimated on the run's own
switching series), estimated with every horizon's regression on the same rows,
as docs/bias_expansion_requirements.md, Section 1, requires.

A row is one window of WINDOW = p + hor consecutive periods of the fitted
series, t - p .. t + hor - 1: the regressors are the p lags y_(t-1)..y_(t-p),
the target of horizon h is y_(t+h-1), h = 1..hor, the horizon convention of
et_al's lp/lp.h. That window is the largest number of consecutive periods one
row of any horizon uses, so a series of N periods gives N - WINDOW + 1 rows,
379 for the 397 fitted periods of a 400-period run. et_al's own fits use
N - p - h + 1 rows at horizon h; at the last horizon, h = hor, its rows are
exactly these.

Regressors, in et_al's column order:

  linear           intercept, then all first lags, all second lags, ...
                   (1 + K p = 21 columns)
  state-dependent  intercept, the lags times 1 - F_t (state 1), the lags
                   times F_t (state 2), F_t the weight et_al's lp_nl_causal
                   uses at t (its fz, already lagged one period)
                   (1 + 2 K p = 41 columns)

Every horizon's coefficients come from one solve against the stacked targets,
column (h - 1) K + k holding the coefficient vector of variable k at
horizon h.

d, the shock matrix, is the unit-scaled Cholesky factor of the residual
covariance of the linear horizon-1 regression, which is the VAR(p) on these
rows, with divisor the number of rows: column j of the factor divided by its
diagonal entry. Both models use it, as lpirfs does.

The response of variable k to shock j at horizon h >= 1 is row k of the
first-lag block of horizon h's coefficients times column j of d, and d itself
at horizon 0. Layout of each K x (hor + 1) x K block: entry
(k (hor + 1) + h) K + j, as applications/lp_system.h stores et_al's responses.
The state-dependent vector is state 1's block followed by state 2's.

The least squares solve uses the normal equations of the design with its
columns scaled to unit norm, a Cholesky factor of them, and one step of
iterative refinement against the residuals. tests/common_rows_lp_correctness.c
measures it against a long double reference.
*/

#include "applications/lp_system.h"
#include <et_al./linalg/solver.h>
#include <math.h>

#define COMMON_ROWS_K LP_SYSTEM_K
#define COMMON_ROWS_P LP_SYSTEM_LAGS
#define COMMON_ROWS_HOR LP_SYSTEM_HOR
#define COMMON_ROWS_WINDOW (COMMON_ROWS_P + COMMON_ROWS_HOR)
#define COMMON_ROWS_N_TARGETS (COMMON_ROWS_K * COMMON_ROWS_HOR)
#define COMMON_ROWS_RESPONSE_DIM (COMMON_ROWS_K * (COMMON_ROWS_HOR + 1) * COMMON_ROWS_K)

enum { COMMON_ROWS_LIN, COMMON_ROWS_NL, COMMON_ROWS_N_MODELS };

static inline int common_rows_n_regressors(int model) {
    return model == COMMON_ROWS_LIN ? 1 + COMMON_ROWS_K * COMMON_ROWS_P : 1 + 2 * COMMON_ROWS_K * COMMON_ROWS_P;
}

/* Entries of a model's response vector: 400 linear, 800 state-dependent. */
static inline int common_rows_response_dim(int model) {
    return model == COMMON_ROWS_LIN ? COMMON_ROWS_RESPONSE_DIM : 2 * COMMON_ROWS_RESPONSE_DIM;
}

/* The number of state blocks whose first lags make responses. */
static inline int common_rows_n_states(int model) { return model == COMMON_ROWS_LIN ? 1 : 2; }

/* The column of the first lag of variable m in state block s (0 for the
   linear model). */
static inline int common_rows_first_lag_column(int state, int m) {
    return 1 + state * COMMON_ROWS_K * COMMON_ROWS_P + m;
}

/* Entry of the response of variable k at horizon h to shock j in state block
   s of the response vector. */
static inline int common_rows_response_index(int state, int k, int h, int j) {
    return state * COMMON_ROWS_RESPONSE_DIM + (k * (COMMON_ROWS_HOR + 1) + h) * COMMON_ROWS_K + j;
}

static inline int common_rows_n_rows(int n_periods) { return n_periods - COMMON_ROWS_WINDOW + 1; }

/*
The rows of one fitted series. y is K x N; fz is N x 1, et_al's weight at
each period, and may be an empty Mat when only the linear rows are wanted.
x_lin is n_rows x 21, x_nl n_rows x 41 (empty without fz), targets
n_rows x 75. Row i is the window starting at period i, so t = i + p.
*/
typedef struct {
    int n_rows;
    Mat x_lin, x_nl, targets;
} CommonRowsDesign;

static inline CommonRowsDesign common_rows_design(Mat y, Mat fz) {
    const int K = COMMON_ROWS_K, p = COMMON_ROWS_P, hor = COMMON_ROWS_HOR;
    assert(y.r == K && "common_rows_lp: y has the wrong number of variables");
    CommonRowsDesign design;
    design.n_rows = common_rows_n_rows(y.c);
    assert(design.n_rows >= 1 + 2 * K * p && "common_rows_lp: fewer rows than regressors");
    const int n_lin = common_rows_n_regressors(COMMON_ROWS_LIN), n_nl = common_rows_n_regressors(COMMON_ROWS_NL);
    design.x_lin = mat_new(design.n_rows, n_lin);
    design.x_nl = fz.d ? mat_new(design.n_rows, n_nl) : (Mat){0};
    design.targets = mat_new(design.n_rows, COMMON_ROWS_N_TARGETS);
    for (int i = 0; i < design.n_rows; i++) {
        int t = i + p;
        AT(design.x_lin, i, 0) = 1;
        for (int lag = 1; lag <= p; lag++)
            for (int m = 0; m < K; m++) AT(design.x_lin, i, 1 + (lag - 1) * K + m) = AT(y, m, t - lag);
        if (fz.d) {
            mreal weight = AT(fz, t, 0);
            AT(design.x_nl, i, 0) = 1;
            for (int c = 1; c < n_lin; c++) {
                AT(design.x_nl, i, c) = (1 - weight) * AT(design.x_lin, i, c);
                AT(design.x_nl, i, K * p + c) = weight * AT(design.x_lin, i, c);
            }
        }
        for (int h = 1; h <= hor; h++)
            for (int k = 0; k < K; k++) AT(design.targets, i, (h - 1) * K + k) = AT(y, k, t + h - 1);
    }
    return design;
}

static inline void common_rows_design_free(CommonRowsDesign *design) {
    mat_free(design->x_lin);
    mat_free(design->x_nl);
    mat_free(design->targets);
    *design = (CommonRowsDesign){0};
}

/*
Least squares of every column of targets (m x q) on x (m x n): beta (n x q)
receives the coefficients. When gram is not NULL it receives x'x / m (n x n),
the Jacobian of the least squares estimating equation
s_T(beta) = (1/m) sum_t x_t (x_t' beta - y_t). refine 1 takes one step of
iterative refinement. Returns 0, or the 1-based index of the first column at
which the Cholesky factor of the scaled normal equations was rejected, in
which case beta is not written. x and targets must be contiguous.
*/
static inline int common_rows_least_squares(Mat x, Mat targets, int refine, mreal *beta, mreal *gram) {
    const int m = x.r, n = x.c, q = targets.c;
    assert(targets.r == m && x.stride == n && targets.stride == q && "common_rows_lp: shapes or strides");
    double scale[64];
    assert(n <= 64 && "common_rows_lp: more regressors than the scale buffer holds");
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
        Mat residual = mat_copy(targets);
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
d from the linear coefficients beta_lin (21 x 75) on the design's rows:
residuals of the horizon-1 columns, their covariance with divisor n_rows, its
Cholesky factor P and d[m][j] = P[m][j] / P[j][j], K x K row-major into d.
Returns 0, or nonzero when the covariance has no Cholesky factor.
*/
static inline int common_rows_shock_matrix(Mat x_lin, Mat targets, const mreal *beta_lin, mreal *d) {
    const int K = COMMON_ROWS_K, m = x_lin.r, n = x_lin.c, q = COMMON_ROWS_N_TARGETS;
    Mat residual = mat_new(m, K);
    for (int i = 0; i < m; i++)
        for (int k = 0; k < K; k++) {
            double fitted = 0;
            for (int c = 0; c < n; c++) fitted += (double)AT(x_lin, i, c) * beta_lin[c * q + k];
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
The response vector of a model from its coefficients beta (n x 75) and d,
common_rows_response_dim(model) entries into out. The responses are linear in
the first-lag coefficients with d held as given, which is how the bias of
montecarlo/least_squares_bias.h is turned into a bias of the responses.
*/
static inline void common_rows_responses(int model, const mreal *beta, const mreal *d, double *out) {
    const int K = COMMON_ROWS_K, hor = COMMON_ROWS_HOR, q = COMMON_ROWS_N_TARGETS;
    for (int s = 0; s < common_rows_n_states(model); s++)
        for (int k = 0; k < K; k++)
            for (int j = 0; j < K; j++) {
                out[common_rows_response_index(s, k, 0, j)] = d[k * K + j];
                for (int h = 1; h <= hor; h++) {
                    double sum = 0;
                    for (int m = 0; m < K; m++)
                        sum += (double)beta[common_rows_first_lag_column(s, m) * q + (h - 1) * K + k] * d[m * K + j];
                    out[common_rows_response_index(s, k, h, j)] = sum;
                }
            }
}

/*
What one fitted run gives: the coefficients and x'x / m of both models, d and
both response vectors. status is 0 when every solve and d succeeded; the
fields are not meaningful otherwise.
*/
typedef struct {
    int status;
    mreal beta[COMMON_ROWS_N_MODELS][(1 + 2 * COMMON_ROWS_K * COMMON_ROWS_P) * COMMON_ROWS_N_TARGETS];
    mreal gram[COMMON_ROWS_N_MODELS][(1 + 2 * COMMON_ROWS_K * COMMON_ROWS_P) * (1 + 2 * COMMON_ROWS_K * COMMON_ROWS_P)];
    mreal d[COMMON_ROWS_K * COMMON_ROWS_K];
    double response[COMMON_ROWS_N_MODELS][2 * COMMON_ROWS_RESPONSE_DIM];
} CommonRowsFit;

static inline void common_rows_fit_design(const CommonRowsDesign *design, int refine, CommonRowsFit *fit) {
    fit->status = common_rows_least_squares(design->x_lin, design->targets, refine, fit->beta[COMMON_ROWS_LIN],
                                            fit->gram[COMMON_ROWS_LIN]);
    if (!fit->status)
        fit->status = common_rows_least_squares(design->x_nl, design->targets, refine, fit->beta[COMMON_ROWS_NL],
                                                fit->gram[COMMON_ROWS_NL]);
    if (!fit->status)
        fit->status = common_rows_shock_matrix(design->x_lin, design->targets, fit->beta[COMMON_ROWS_LIN], fit->d);
    if (fit->status) return;
    for (int model = 0; model < COMMON_ROWS_N_MODELS; model++)
        common_rows_responses(model, fit->beta[model], fit->d, fit->response[model]);
}

/*
The fitted series of one stored run (applications/lp_system.h,
lp_system_from_stored), lambda by hp_estimate on its switching series and
et_al's causal weight at that lambda, fz, which the caller must mat_free.
Returns 0 when the switching series is not finite or the weight could not be
computed, with nothing allocated in *fz.
*/
static inline int common_rows_weight(Mat y, Mat switching, Mat *fz, double *lambda) {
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
    for (int t = COMMON_ROWS_P; t < fz->r; t++)
        if (MISNAN(AT(*fz, t, 0)) || MISINF(AT(*fz, t, 0))) {
            mat_free(*fz);
            *fz = (Mat){0};
            return 0;
        }
    return 1;
}

/* One stored run fitted: the design built, both models solved with
   refinement. Returns fit->status, or -1 when the weight could not be
   computed. */
static inline int common_rows_fit_stored(Mat stored, CommonRowsFit *fit, double *lambda) {
    Mat y, switching, fz;
    lp_system_from_stored(stored, &y, &switching);
    fit->status = -1;
    if (common_rows_weight(y, switching, &fz, lambda)) {
        CommonRowsDesign design = common_rows_design(y, fz);
        common_rows_fit_design(&design, 1, fit);
        common_rows_design_free(&design);
        mat_free(fz);
    }
    mat_free(switching);
    mat_free(y);
    return fit->status;
}

/*
Least squares on a bootstrap draw's rows without forming them: row i of the
benchmark enters the draw counts[i] times, so the draw's normal equations are
x' W x beta = x' W y with W = diag(counts), accumulated over the rows drawn at
least once. Then the normal equations scaled to a unit diagonal, their
Cholesky factor in place and the two triangular solves, all in the thread's
own buffers, gram n x n, cross n x q and scale n: with 16 benchmarks of
montecarlo/common_rows_lp_benchmark_bias.c side by side, gathering the rows and solving
through common_rows_least_squares made each draw about 8 times slower than
with one. A pivot is rejected by mat_chol's rule, pivot^2 <=
mat_rank_tolerance(n) times its diagonal entry. Returns 0, or the 1-based
index of a rejected pivot, with beta (n x q) holding the coefficients
otherwise. A Cholesky solve in caller-owned buffers is a primitive et_al lacks.
*/
static inline int common_rows_weighted_least_squares(Mat x, Mat targets, const int *counts, double *gram_buffer,
                                                    double *cross_buffer, double *scale_buffer, mreal *beta) {
    const int m = x.r, n = x.c, q = targets.c;
    double *restrict gram = gram_buffer, *restrict cross = cross_buffer, *restrict scale = scale_buffer;
    for (int i = 0; i < n * n; i++) gram[i] = 0;
    for (int i = 0; i < n * q; i++) cross[i] = 0;
    for (int i = 0; i < m; i++) {
        if (!counts[i]) continue;
        const mreal *restrict xi = &AT(x, i, 0), *restrict yi = &AT(targets, i, 0);
        const double c = counts[i];
        for (int a = 0; a < n; a++) {
            const double s = c * xi[a];
            double *restrict g = gram + a * n, *restrict r = cross + a * q;
            for (int e = a; e < n; e++) g[e] += s * xi[e];
            for (int j = 0; j < q; j++) r[j] += s * yi[j];
        }
    }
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
    for (int a = 0; a < n; a++)
        for (int j = 0; j < q; j++) cross[a * q + j] *= scale[a];
    for (int a = 0; a < n; a++) {
        double *restrict r = cross + a * q;
        for (int l = 0; l < a; l++) {
            const double f = gram[a * n + l];
            const double *restrict s = cross + l * q;
            for (int j = 0; j < q; j++) r[j] -= f * s[j];
        }
        const double inverse = 1 / gram[a * n + a];
        for (int j = 0; j < q; j++) r[j] *= inverse;
    }
    for (int a = n - 1; a >= 0; a--) {
        double *restrict r = cross + a * q;
        for (int l = a + 1; l < n; l++) {
            const double f = gram[l * n + a];
            const double *restrict s = cross + l * q;
            for (int j = 0; j < q; j++) r[j] -= f * s[j];
        }
        const double inverse = 1 / gram[a * n + a];
        for (int j = 0; j < q; j++) r[j] *= inverse;
    }
    for (int a = 0; a < n; a++)
        for (int j = 0; j < q; j++) beta[a * q + j] = (mreal)(cross[a * q + j] * scale[a]);
    return 0;
}

#endif /* MONTECARLO_COMMON_ROWS_LP_H */
