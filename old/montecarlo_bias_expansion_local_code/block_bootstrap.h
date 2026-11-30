#ifndef MONTECARLO_BLOCK_BOOTSTRAP_H
#define MONTECARLO_BLOCK_BOOTSTRAP_H

/*
The circular block bootstrap of Politis and Romano (1992) over n items, and
the block length rule of Politis and White (2004, Section 3.3, eq. (14)) for
it, as docs/bias_expansion_requirements.md, Section 6, states them. General
primitives, to be moved to et_al.

Block length of a scalar series Z_1..Z_N with mean Z_bar:

1. R(k) = (1/N) sum_{t=1}^{N-|k|} (Z_t - Z_bar)(Z_{t+|k|} - Z_bar),
   rho(k) = R(k) / R(0).
2. q the smallest positive integer with |rho(q + j)| < 2 sqrt(log10(N) / N)
   for j = 1..K_N, K_N = max(5, ceil(sqrt(log10 N))). When no q with
   q + K_N <= N - 1 qualifies, q = N - 1 - K_N.
3. kappa = 2 q, lambda(t) = 1 for |t| <= 1/2, 2 (1 - |t|) for 1/2 < |t| <= 1,
   0 beyond.
4. G = sum_{k=-kappa}^{kappa} lambda(k / kappa) |k| R(k),
   g0 = sum_{k=-kappa}^{kappa} lambda(k / kappa) R(k).
5. D_CB = (4/3) g0^2.
6. l = round((2 G^2 / D_CB)^(1/3) N^(1/3)), within [1, max_length].
*/

#include <et_al./random/random.h>
#include <math.h>
#include <stdlib.h>
#include <assert.h>

static inline double _block_bootstrap_flat_top(double t) {
    double a = fabs(t);
    if (a <= 0.5) return 1;
    if (a <= 1) return 2 * (1 - a);
    return 0;
}

/* (1/N) sum_t (Z_t - mean)(Z_{t+k} - mean). */
static inline double _block_bootstrap_autocovariance(const double *z, int n, double mean, int k) {
    double sum = 0;
    for (int t = 0; t + k < n; t++) sum += (z[t] - mean) * (z[t + k] - mean);
    return sum / n;
}

/* The block length of the rule above for z[0..n-1], or 0 when the series has
   no variance, which leaves the rule undefined. */
static inline int politis_white_circular_block_length(const double *z, int n, int max_length) {
    const int K_N = (int)fmax(5, ceil(sqrt(log10((double)n))));
    assert(n > K_N + 2 && "block_bootstrap: series too short for the block length rule");
    double mean = 0;
    for (int t = 0; t < n; t++) mean += z[t];
    mean /= n;
    double *R = malloc((size_t)n * sizeof(double));
    unsigned char *known = calloc((size_t)n + 1, 1);
    assert(R && known && "block_bootstrap: out of memory");
    R[0] = _block_bootstrap_autocovariance(z, n, mean, 0);
    known[0] = 1;
    if (!(R[0] > 0)) {
        free(known);
        free(R);
        return 0;
    }
#define _BLOCK_BOOTSTRAP_R(k) \
    (known[k] ? R[k] : (known[k] = 1, R[k] = _block_bootstrap_autocovariance(z, n, mean, k)))
    const double bound = 2 * sqrt(log10((double)n) / n);
    const int q_max = n - 1 - K_N;
    int q = q_max;
    for (int candidate = 1; candidate <= q_max; candidate++) {
        int small = 1;
        for (int j = 1; j <= K_N && small; j++)
            small = fabs(_BLOCK_BOOTSTRAP_R(candidate + j) / R[0]) < bound;
        if (small) {
            q = candidate;
            break;
        }
    }
    int kappa = 2 * q < n - 1 ? 2 * q : n - 1;
    double G = 0, g0 = R[0];
    for (int k = 1; k <= kappa; k++) {
        double weight = _block_bootstrap_flat_top((double)k / kappa);
        double r = _BLOCK_BOOTSTRAP_R(k);
        G += 2 * weight * k * r;
        g0 += 2 * weight * r;
    }
#undef _BLOCK_BOOTSTRAP_R
    free(known);
    free(R);
    double D = 4.0 / 3.0 * g0 * g0;
    double length = D > 0 ? floor(cbrt(2 * G * G / D) * cbrt((double)n) + 0.5) : max_length;
    if (length < 1) length = 1;
    if (length > max_length) length = max_length;
    return (int)length;
}

static inline int _block_bootstrap_compare_int(const void *a, const void *b) {
    return *(const int *)a - *(const int *)b;
}

/* The median of count positive integers, a half rounded up. Sorts values. */
static inline int block_length_median(int *values, int count) {
    assert(count >= 1 && "block_bootstrap: a median of nothing");
    qsort(values, (size_t)count, sizeof(int), _block_bootstrap_compare_int);
    if (count % 2) return values[count / 2];
    return (values[count / 2 - 1] + values[count / 2] + 1) / 2;
}

/* One circular block bootstrap draw of n item indices into rows: the items
   wrapped circularly, ceil(n / block_length) block starts drawn independently
   and uniformly from 0..n-1, the blocks of block_length consecutive items
   concatenated and the first n kept. */
static inline void circular_block_bootstrap_rows(Rng *rng, int n, int block_length, int *rows) {
    assert(block_length >= 1 && block_length <= n && "block_bootstrap: block length outside [1, n]");
    int at = 0;
    while (at < n) {
        int start = (int)rng_below(rng, (uint64_t)n);
        for (int j = 0; j < block_length && at < n; j++) rows[at++] = (start + j) % n;
    }
}

#endif /* MONTECARLO_BLOCK_BOOTSTRAP_H */
