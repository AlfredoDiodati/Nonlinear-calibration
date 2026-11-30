/*
Whether montecarlo/least_squares_bias.h estimates the finite-sample bias of
least squares coefficients, -H^-1 C of docs/bias_expansion_requirements.md
(5.10), from independent replications.

1. A local projection of a Gaussian AR(1), y_t = c + rho y_(t-1) + e_t with
   c = 0.5, rho = 0.6, e_t standard normal, y_0 drawn from the stationary law:
   on the rows t = 1..T, T = 100, the targets y_t and y_(t+1) regressed on
   (1, y_(t-1)), two columns sharing one design, with pseudo-true coefficients
   (c, rho) and (c (1 + rho), rho^2). The empirical bias is the mean of the
   estimates over 400,000 samples (rng_new(20261201, 0)), minus the
   pseudo-true values; the formula is evaluated on 40,000 other samples
   (rng_new(20261201, 1)). Pass: every slope and intercept bias of the formula
   within 4 combined standard errors plus 10% of the empirical bias, the
   standard error of the formula taken from 10 batches of 4,000. Also
   reported: Kendall's approximation to the slope bias at horizon 1,
   -(1 + 3 rho) / T.
2. A regression with a strictly exogenous regressor, y_t = 1 + 2 x_t + e_t,
   x_t and e_t independent standard normal, T = 100: least squares is
   unbiased, so the formula must be within 4 of its batch standard errors of
   zero (40,000 samples, rng_new(20261201, 2)).
3. Two replications with equal x'x: C is zero and so is the bias.

Writes out/tests/least_squares_bias_correctness_report.txt. Exits 1 on any
failure.
*/

#include "montecarlo/least_squares_bias.h"
#include <et_al./random/random.h>
#include <stdio.h>
#include <sys/stat.h>

#define REPORT "out/tests/least_squares_bias_correctness_report.txt"
#define T 100
#define C_TRUE 0.5
#define RHO 0.6
#define N_EMPIRICAL 400000
#define N_FORMULA 40000
#define N_BATCHES 10

static int failures = 0;

static void check(FILE *report, int ok, const char *what) {
    fprintf(report, "%s  %s\n", ok ? "pass" : "FAIL", what);
    if (!ok) failures++;
}

/* One AR(1) sample's x'x / T (2 x 2) and coefficients (2 x 2: rows intercept
   and slope, columns horizon 1 and 2). */
static void ar_sample(Rng *rng, mreal *gram, mreal *beta) {
    double y[T + 2];
    y[0] = C_TRUE / (1 - RHO) + rng_normal(rng) / sqrt(1 - RHO * RHO);
    for (int t = 1; t < T + 2; t++) y[t] = C_TRUE + RHO * y[t - 1] + rng_normal(rng);
    double s1 = 0, sx = 0, sxx = 0, sy[2] = { 0, 0 }, sxy[2] = { 0, 0 };
    for (int t = 1; t <= T; t++) {
        double x = y[t - 1];
        s1 += 1;
        sx += x;
        sxx += x * x;
        for (int h = 0; h < 2; h++) {
            sy[h] += y[t + h];
            sxy[h] += x * y[t + h];
        }
    }
    gram[0] = (mreal)(s1 / T);
    gram[1] = gram[2] = (mreal)(sx / T);
    gram[3] = (mreal)(sxx / T);
    double det = s1 * sxx - sx * sx;
    for (int h = 0; h < 2; h++) {
        beta[0 * 2 + h] = (mreal)((sxx * sy[h] - sx * sxy[h]) / det);
        beta[1 * 2 + h] = (mreal)((s1 * sxy[h] - sx * sy[h]) / det);
    }
}

static void exogenous_sample(Rng *rng, mreal *gram, mreal *beta) {
    double s1 = 0, sx = 0, sxx = 0, sy = 0, sxy = 0;
    for (int t = 0; t < T; t++) {
        double x = rng_normal(rng), y = 1 + 2 * x + rng_normal(rng);
        s1 += 1;
        sx += x;
        sxx += x * x;
        sy += y;
        sxy += x * y;
    }
    gram[0] = (mreal)(s1 / T);
    gram[1] = gram[2] = (mreal)(sx / T);
    gram[3] = (mreal)(sxx / T);
    double det = s1 * sxx - sx * sx;
    beta[0] = (mreal)((sxx * sy - sx * sxy) / det);
    beta[1] = (mreal)((s1 * sxy - sx * sy) / det);
}

/* The formula on n_batches batches of samples: mean and standard error of
   the mean over batches, per coefficient. */
static void formula_batches(void (*sample)(Rng *, mreal *, mreal *), int q, Rng *rng, int n_samples, double *mean,
                            double *standard_error) {
    const int n = 2, per_batch = n_samples / N_BATCHES;
    mreal *gram = malloc((size_t)per_batch * n * n * sizeof(mreal));
    mreal *beta = malloc((size_t)per_batch * n * q * sizeof(mreal));
    double bias[4], sum[4] = { 0 }, sum_squares[4] = { 0 };
    assert(gram && beta);
    for (int batch = 0; batch < N_BATCHES; batch++) {
        for (int r = 0; r < per_batch; r++) sample(rng, gram + (size_t)r * n * n, beta + (size_t)r * n * q);
        int status = least_squares_bias(gram, beta, per_batch, n, q, bias);
        assert(status == 0);
        for (int i = 0; i < n * q; i++) {
            sum[i] += bias[i];
            sum_squares[i] += bias[i] * bias[i];
        }
    }
    for (int i = 0; i < n * q; i++) {
        mean[i] = sum[i] / N_BATCHES;
        double variance = (sum_squares[i] - N_BATCHES * mean[i] * mean[i]) / (N_BATCHES - 1);
        standard_error[i] = sqrt(variance / N_BATCHES);
    }
    free(beta);
    free(gram);
}

int main(void) {
    mkdir("out/tests", 0755);
    FILE *report = fopen(REPORT, "w");
    assert(report);
    char line[256];

    Rng rng = rng_new(20261201, 0);
    double sum[4] = { 0 }, sum_squares[4] = { 0 };
    mreal gram[4], beta[4];
    for (int r = 0; r < N_EMPIRICAL; r++) {
        ar_sample(&rng, gram, beta);
        for (int i = 0; i < 4; i++) {
            sum[i] += beta[i];
            sum_squares[i] += (double)beta[i] * beta[i];
        }
    }
    const double truth[4] = { C_TRUE, C_TRUE * (1 + RHO), RHO, RHO * RHO };
    const char *name[4] = { "intercept, horizon 1", "intercept, horizon 2", "slope, horizon 1", "slope, horizon 2" };
    double empirical[4], empirical_se[4], formula[4], formula_se[4];
    for (int i = 0; i < 4; i++) {
        double mean = sum[i] / N_EMPIRICAL;
        empirical[i] = mean - truth[i];
        empirical_se[i] = sqrt((sum_squares[i] / N_EMPIRICAL - mean * mean) / N_EMPIRICAL);
    }
    Rng formula_rng = rng_new(20261201, 1);
    formula_batches(ar_sample, 2, &formula_rng, N_FORMULA, formula, formula_se);
    fprintf(report, "AR(1) local projection, c = %.1f, rho = %.1f, T = %d\n", C_TRUE, RHO, T);
    fprintf(report, "Kendall's approximation to the horizon-1 slope bias: %.5f\n", -(1 + 3 * RHO) / T);
    for (int i = 0; i < 4; i++) {
        double tolerance = 4 * sqrt(empirical_se[i] * empirical_se[i] + formula_se[i] * formula_se[i])
                         + 0.1 * fabs(empirical[i]);
        snprintf(line, sizeof line, "%s: empirical %.5f (se %.5f), formula %.5f (se %.5f), tolerance %.5f", name[i],
                 empirical[i], empirical_se[i], formula[i], formula_se[i], tolerance);
        check(report, fabs(formula[i] - empirical[i]) <= tolerance, line);
    }

    Rng exogenous_rng = rng_new(20261201, 2);
    double zero[2], zero_se[2];
    formula_batches(exogenous_sample, 1, &exogenous_rng, N_FORMULA, zero, zero_se);
    for (int i = 0; i < 2; i++) {
        snprintf(line, sizeof line, "exogenous regressor, %s: formula %.6f (se %.6f), must be within 4 se of 0",
                 i ? "slope" : "intercept", zero[i], zero_se[i]);
        check(report, fabs(zero[i]) <= 4 * zero_se[i], line);
    }

    mreal equal_gram[8] = { 1, 0.3, 0.3, 2, 1, 0.3, 0.3, 2 }, two_beta[4] = { 1, 2, 3, 5 };
    double equal_bias[2];
    int status = least_squares_bias(equal_gram, two_beta, 2, 2, 1, equal_bias);
    snprintf(line, sizeof line, "equal x'x in both replications: bias %.3g %.3g", equal_bias[0], equal_bias[1]);
    check(report, status == 0 && equal_bias[0] == 0 && equal_bias[1] == 0, line);

    fprintf(report, "\n%s\n", failures ? "FAILED" : "all passed");
    fclose(report);
    printf("least_squares_bias_correctness: %s, report in %s\n", failures ? "FAILED" : "passed", REPORT);
    return failures ? 1 : 0;
}
