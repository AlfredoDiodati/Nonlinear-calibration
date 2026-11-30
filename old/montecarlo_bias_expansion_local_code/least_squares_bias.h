#ifndef MONTECARLO_LEAST_SQUARES_BIAS_H
#define MONTECARLO_LEAST_SQUARES_BIAS_H

/*
The second-order bias of a least squares estimator from independent
replications, docs/bias_expansion_requirements.md, (5.10) in the least squares
case. The estimating equation is s_T(beta) = (1/T) sum_t x_t (x_t' beta - y_t),
so H_T = x'x / T does not depend on beta, R_T = 0 and v = 0, and the bias of
the coefficient vector of one equation is

    b_beta = -H^-1 C,    C_a = sum_c Cov(H_T,ac, beta_hat_c).

From M replications with H_T,r and beta_hat_r (r = 1..M), the estimate of
Section 5.6: H_hat the mean of H_T,r, and

    C_hat = (1 / (M - 1)) sum_r (H_T,r - H_bar)(beta_hat_r - beta_bar),

which is C_a summed over c, all sample covariances with divisor M - 1. Every
equation of a system regressed on the same x shares H, so the q equations are
the q columns of one n x q coefficient matrix and are done in one solve.

A general primitive, to be moved to et_al.
*/

#include <et_al./linalg/solver.h>

/*
gram holds M matrices n x n (replication r at gram + r n n), beta M matrices
n x q, row-major. bias (n x q) receives -H_hat^-1 C_hat. Two passes: means,
then centred products. Returns 0, or nonzero when H_hat has no Cholesky
factor, in which case bias is not written.
*/
static inline int least_squares_bias(const mreal *gram, const mreal *beta, int M, int n, int q, double *bias) {
    assert(M >= 2 && "least_squares_bias: a covariance needs at least two replications");
    Mat gram_mean = mat_new(n, n);
    double *beta_mean = calloc((size_t)n * q, sizeof(double));
    double *cross = calloc((size_t)n * q, sizeof(double));
    double *centred_gram = malloc((size_t)n * n * sizeof(double));
    assert(beta_mean && cross && centred_gram && "least_squares_bias: out of memory");
    double *gram_sum = calloc((size_t)n * n, sizeof(double));
    assert(gram_sum && "least_squares_bias: out of memory");
    for (int r = 0; r < M; r++) {
        for (int i = 0; i < n * n; i++) gram_sum[i] += gram[(size_t)r * n * n + i];
        for (int i = 0; i < n * q; i++) beta_mean[i] += beta[(size_t)r * n * q + i];
    }
    for (int i = 0; i < n * n; i++) gram_sum[i] /= M;
    for (int i = 0; i < n * q; i++) beta_mean[i] /= M;
    for (int r = 0; r < M; r++) {
        const mreal *g = gram + (size_t)r * n * n, *b = beta + (size_t)r * n * q;
        for (int i = 0; i < n * n; i++) centred_gram[i] = g[i] - gram_sum[i];
        for (int a = 0; a < n; a++)
            for (int c = 0; c < n; c++) {
                double weight = centred_gram[a * n + c];
                const mreal *b_row = b + (size_t)c * q;
                const double *mean_row = beta_mean + (size_t)c * q;
                double *out = cross + (size_t)a * q;
                for (int j = 0; j < q; j++) out[j] += weight * (b_row[j] - mean_row[j]);
            }
    }
    /* H_hat is solved with its rows and columns scaled to a unit diagonal,
       since the regressors' units differ by orders of magnitude. */
    double *scale = malloc((size_t)n * sizeof(double));
    assert(scale && "least_squares_bias: out of memory");
    for (int a = 0; a < n; a++) scale[a] = gram_sum[a * n + a] > 0 ? 1 / sqrt(gram_sum[a * n + a]) : 1;
    for (int a = 0; a < n; a++)
        for (int c = 0; c < n; c++) AT(gram_mean, a, c) = (mreal)(gram_sum[a * n + c] * scale[a] * scale[c]);
    int status = 0;
    Mat factor = mat_chol(gram_mean, &status);
    if (!status) {
        Mat right = mat_new(n, q);
        for (int a = 0; a < n; a++)
            for (int j = 0; j < q; j++) AT(right, a, j) = (mreal)(cross[a * q + j] / (M - 1) * scale[a]);
        Mat half = mat_triangular_solve(factor, right, 'L', 'N', 'N');
        Mat solved = mat_triangular_solve(factor, half, 'L', 'T', 'N');
        for (int a = 0; a < n; a++)
            for (int j = 0; j < q; j++) bias[a * q + j] = -(double)AT(solved, a, j) * scale[a];
        mat_free(solved);
        mat_free(half);
        mat_free(right);
    }
    mat_free(factor);
    free(scale);
    free(gram_sum);
    free(centred_gram);
    free(cross);
    free(beta_mean);
    mat_free(gram_mean);
    return status;
}

#endif /* MONTECARLO_LEAST_SQUARES_BIAS_H */
