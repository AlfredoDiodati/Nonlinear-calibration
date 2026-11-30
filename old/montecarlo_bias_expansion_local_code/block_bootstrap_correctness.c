/*
Whether montecarlo/block_bootstrap.h implements the circular block bootstrap
and the Politis and White (2004) block length rule of
docs/bias_expansion_requirements.md, Section 6.

1. The block length against a second implementation written here from the
   rule, which computes every autocovariance up front instead of on demand:
   equal on 500 series of 379 points (the rows of a run), Gaussian AR(1)
   series with rho drawn uniformly in [-0.5, 0.95] from rng_new(20261202, i).
2. The block length against its population value for a long series: for an
   AR(1) with coefficient rho the rule's target is
   6^(1/3) (rho / (1 - rho^2))^(2/3) N^(1/3), 64.4 at rho = 0.5 and
   N = 100,000. Pass: the estimate within 15% of it (rng_new(20261202, 1000)).
3. A constant series has no variance: block length 0.
4. The draw: every row index in [0, n), consecutive within a block modulo n,
   and over 20,000 draws at n = 379, l = 6 (rng_new(20261202, 2000)) every
   index appears on average once per draw, within 5 standard errors, which is
   what centres the bootstrap mean of a sample mean at the sample mean.
5. The median: of 1 3 2 is 2, of 1 2 3 4 is 3 (2.5 rounded up), of 5 5 is 5.

Writes out/tests/block_bootstrap_correctness_report.txt. Exits 1 on any
failure.
*/

#include "montecarlo/block_bootstrap.h"
#include <stdio.h>
#include <sys/stat.h>

#define REPORT "out/tests/block_bootstrap_correctness_report.txt"

static int failures = 0;

static void check(FILE *report, int ok, const char *what) {
    fprintf(report, "%s  %s\n", ok ? "pass" : "FAIL", what);
    if (!ok) failures++;
}

static void ar_series(Rng *rng, double rho, int n, double *z) {
    double x = rng_normal(rng) / sqrt(1 - rho * rho);
    for (int t = 0; t < n; t++) {
        z[t] = x;
        x = rho * x + rng_normal(rng);
    }
}

/* The rule with every R(k) computed first. */
static int reference_block_length(const double *z, int n, int max_length) {
    int K_N = (int)ceil(sqrt(log10((double)n)));
    if (K_N < 5) K_N = 5;
    double mean = 0;
    for (int t = 0; t < n; t++) mean += z[t];
    mean /= n;
    double *R = malloc((size_t)n * sizeof(double));
    for (int k = 0; k < n; k++) {
        double s = 0;
        for (int t = 0; t < n - k; t++) s += (z[t] - mean) * (z[t + k] - mean);
        R[k] = s / n;
    }
    double c = 2 * sqrt(log10((double)n) / n);
    int q = n - 1 - K_N;
    for (int candidate = 1; candidate <= n - 1 - K_N; candidate++) {
        int all = 1;
        for (int j = 1; j <= K_N; j++)
            if (!(fabs(R[candidate + j] / R[0]) < c)) all = 0;
        if (all) {
            q = candidate;
            break;
        }
    }
    int kappa = 2 * q > n - 1 ? n - 1 : 2 * q;
    double G = 0, g0 = 0;
    for (int k = -kappa; k <= kappa; k++) {
        double t = fabs((double)k / kappa), lambda = t <= 0.5 ? 1 : t <= 1 ? 2 * (1 - t) : 0;
        G += lambda * abs(k) * R[abs(k)];
        g0 += lambda * R[abs(k)];
    }
    free(R);
    double D = 4.0 / 3.0 * g0 * g0;
    double length = round(pow(2 * G * G / D, 1.0 / 3.0) * pow((double)n, 1.0 / 3.0));
    if (length < 1) length = 1;
    if (length > max_length) length = max_length;
    return (int)length;
}

int main(void) {
    mkdir("out/tests", 0755);
    FILE *report = fopen(REPORT, "w");
    assert(report);
    char line[256];

    const int n = 379;
    double z[379];
    int agree = 1, smallest = 1 << 30, largest = 0;
    for (int i = 0; i < 500; i++) {
        Rng rng = rng_new(20261202, (uint64_t)i);
        double rho = -0.5 + 1.45 * rng_uniform(&rng);
        ar_series(&rng, rho, n, z);
        int got = politis_white_circular_block_length(z, n, n), expected = reference_block_length(z, n, n);
        if (got != expected) agree = 0;
        if (got < smallest) smallest = got;
        if (got > largest) largest = got;
    }
    snprintf(line, sizeof line, "500 AR(1) series of 379 points: equal to the reference (lengths %d to %d)", smallest,
             largest);
    check(report, agree, line);

    const int long_n = 100000;
    double *long_series = malloc((size_t)long_n * sizeof(double));
    Rng long_rng = rng_new(20261202, 1000);
    ar_series(&long_rng, 0.5, long_n, long_series);
    double target = cbrt(6.0) * pow(0.5 / 0.75, 2.0 / 3.0) * cbrt((double)long_n);
    int estimate = politis_white_circular_block_length(long_series, long_n, long_n);
    snprintf(line, sizeof line, "AR(1) rho 0.5, N 100000: estimate %d, population value %.1f", estimate, target);
    check(report, fabs(estimate - target) <= 0.15 * target, line);
    free(long_series);

    for (int t = 0; t < n; t++) z[t] = 3.25;
    check(report, politis_white_circular_block_length(z, n, n) == 0, "a constant series: block length 0");

    const int n_draws = 20000, block_length = 6;
    int rows[379];
    long *appearances = calloc((size_t)n, sizeof(long));
    int in_range = 1, consecutive = 1;
    Rng draw_rng = rng_new(20261202, 2000);
    for (int b = 0; b < n_draws; b++) {
        circular_block_bootstrap_rows(&draw_rng, n, block_length, rows);
        for (int i = 0; i < n; i++) {
            if (rows[i] < 0 || rows[i] >= n) in_range = 0;
            else appearances[rows[i]]++;
            if (i % block_length && rows[i] != (rows[i - 1] + 1) % n) consecutive = 0;
        }
    }
    check(report, in_range, "every drawn index in [0, n)");
    check(report, consecutive, "indices consecutive modulo n within each block");
    /* Each draw has 64 blocks, the last cut to 4 items, so an index appears
       a sum of 64 Bernoulli terms per draw; the standard error of the mean
       over draws is below sqrt(64 * 6 / 379 / n_draws). */
    double bound = 5 * sqrt(64.0 * 6 / 379 / n_draws), worst = 0;
    for (int i = 0; i < n; i++) worst = fmax(worst, fabs((double)appearances[i] / n_draws - 1));
    snprintf(line, sizeof line, "mean appearances per draw within %.4f of 1 for every index (largest gap %.4f)", bound,
             worst);
    check(report, worst <= bound, line);
    free(appearances);

    int odd[3] = { 1, 3, 2 }, even[4] = { 1, 2, 3, 4 }, pair[2] = { 5, 5 };
    check(report, block_length_median(odd, 3) == 2 && block_length_median(even, 4) == 3
                  && block_length_median(pair, 2) == 5, "median of 1 3 2, 1 2 3 4, 5 5");

    fprintf(report, "\n%s\n", failures ? "FAILED" : "all passed");
    fclose(report);
    printf("block_bootstrap_correctness: %s, report in %s\n", failures ? "FAILED" : "passed", REPORT);
    return failures ? 1 : 0;
}
