/*
Whether montecarlo/weighted_bias_corrected_loss.h computes the weighted
bias-corrected loss

    L_is = sum_h w_h [ (IR_ish - b_ih - IR*_dh)^2 - c (IR_ish - IR_bar_ih)^2 ],
    w_h = (1 / sigma_h) / sum_j (1 / sigma_j),

sigma_h the sample variance of entry h over the reference runs (divisor
M - 1) averaged over the configurations, c = M / (M + 1).

1. Weights against a reference written here from the definition, on a
   synthetic cache of 6 configurations, 14 runs (the last 5 the reference
   runs) and 11 entries at magnitudes from 1e-3 to 1e3, where entry 0 is 0 and
   entry 1 is 1 in every run of every configuration: those two get weight 0,
   the weights sum to 1, and every other weight matches to 1e-12 relative.
2. The variance term and the loss matrices of 3 benchmarks against a reference
   from the definition, at one thread and at every hardware thread, to 1e-10
   relative to the largest loss.
3. With every weight 1 / entries, the loss equals the unweighted
   bias-corrected loss of montecarlo/bias_corrected_loss.h to 1e-12 relative.
4. Units. Entry 4 multiplied by 1024 and entry 7 by 1/8 in every run, in the
   biases and in the benchmarks' responses (powers of two, so the float cache
   holds the rescaled values exactly): every weighted loss is multiplied by
   one common factor, the ratio of the normalisers sum_j 1 / sigma_j, to
   1e-12 relative, which leaves the Seri et al. test statistic unchanged; the
   unweighted losses change otherwise.

Writes out/tests/weighted_bias_corrected_loss_correctness_report.txt. Exits 1
on any failure.
*/

#include "montecarlo/bias_corrected_loss.h"
#include "montecarlo/weighted_bias_corrected_loss.h"
#include <et_al./random/random.h>
#include <stdio.h>
#include <math.h>

#define REPORT "out/tests/weighted_bias_corrected_loss_correctness_report.txt"
#define N_SAMPLES 6
#define N_RUNS 14
#define DIM 11
#define N_MEAN 5
#define N_BATCH 3

static int failures = 0;

static void check(FILE *report, int ok, const char *what) {
    fprintf(report, "%s  %s\n", ok ? "pass" : "FAIL", what);
    if (!ok) failures++;
}

/* The synthetic inputs: the cache, the reference and kept runs, each
   configuration's bias and the benchmarks' responses less their own bias. */
typedef struct {
    ResponseCache cache;
    int mean_runs[N_MEAN], kept[N_RUNS], n_kept;
    double shift[N_SAMPLES * DIM], reference[DIM * N_BATCH];
} Inputs;

static Inputs inputs_new(void) {
    static const double magnitude[N_SAMPLES] = { 1, 1e3, 1e-3, 3.5, 40, 0.25 };
    Inputs in;
    ResponseCache cache = { MODEL_LP_LIN, N_SAMPLES, N_RUNS, DIM, NULL, 0, NULL, 0 };
    cache.data = malloc((size_t)N_SAMPLES * N_RUNS * DIM * sizeof(float));
    assert(cache.data);
    Rng rng = rng_new(20261207, 0);
    for (int sample = 0; sample < N_SAMPLES; sample++)
        for (int run = 0; run < N_RUNS; run++) {
            float *cell = response_slot(&cache, sample, run);
            cell[0] = 0;
            cell[1] = 1;
            for (int h = 2; h < DIM; h++) cell[h] = (float)(magnitude[sample] * (h % 4 + (0.2 + 0.3 * h) * rng_normal(&rng)));
        }
    in.cache = cache;
    for (int r = 0; r < N_MEAN; r++) in.mean_runs[r] = N_RUNS - N_MEAN + r;
    in.n_kept = 0;
    for (int r = 0; r < N_RUNS - N_MEAN; r++) if (r != 3) in.kept[in.n_kept++] = r;
    for (int i = 0; i < N_SAMPLES * DIM; i++) in.shift[i] = i % DIM < 2 ? 0 : 0.05 * rng_normal(&rng);
    for (int h = 0; h < DIM; h++)
        for (int k = 0; k < N_BATCH; k++)
            in.reference[h * N_BATCH + k] = h == 0 ? 0 : h == 1 ? 1 : h % 4 + 2 * rng_normal(&rng);
    return in;
}

static double entry_mean(const Inputs *in, int sample, int h) {
    double mean = 0;
    for (int r = 0; r < N_MEAN; r++) mean += (double)response_slot(&in->cache, sample, in->mean_runs[r])[h];
    return mean / N_MEAN;
}

static void reference_weights(const Inputs *in, double *weight) {
    double inverse_sum = 0;
    for (int h = 0; h < DIM; h++) {
        double sigma = 0;
        for (int sample = 0; sample < N_SAMPLES; sample++) {
            double mean = entry_mean(in, sample, h), variance = 0;
            for (int r = 0; r < N_MEAN; r++) {
                double deviation = (double)response_slot(&in->cache, sample, in->mean_runs[r])[h] - mean;
                variance += deviation * deviation;
            }
            sigma += variance / (N_MEAN - 1);
        }
        sigma /= N_SAMPLES;
        weight[h] = sigma > 0 ? 1 / sigma : 0;
        inverse_sum += weight[h];
    }
    for (int h = 0; h < DIM; h++) weight[h] /= inverse_sum;
}

/* L_is from the definition for kept row `row`, configuration `sample` and
   benchmark k. */
static double reference_loss(const Inputs *in, const double *weight, int row, int sample, int k) {
    const double c = (double)N_MEAN / (N_MEAN + 1);
    const float *cell = response_slot(&in->cache, sample, in->kept[row]);
    double loss = 0;
    for (int h = 0; h < DIM; h++) {
        double error = (double)cell[h] - in->shift[sample * DIM + h] - in->reference[h * N_BATCH + k];
        double deviation = (double)cell[h] - entry_mean(in, sample, h);
        loss += weight[h] * (error * error - c * deviation * deviation);
    }
    return loss;
}

static void weighted_losses(const Inputs *in, const double *weight, Mat *losses, int n_threads) {
    double own_deviation[N_SAMPLES * N_RUNS];
    weighted_loss_deviations(&in->cache, in->mean_runs, N_MEAN, in->kept, in->n_kept, weight, own_deviation,
                             n_threads);
    weighted_loss_fill(&in->cache, in->kept, in->n_kept, in->reference, N_BATCH, N_BATCH, in->shift, weight,
                       own_deviation, losses, n_threads);
}

static void unweighted_losses(const Inputs *in, Mat *losses) {
    double own_deviation[N_SAMPLES * N_RUNS];
    own_deviation_loss_held_out_mean_deviations(&in->cache, in->mean_runs, N_MEAN, in->kept, in->n_kept,
                                                own_deviation, 1);
    bias_corrected_loss_fill(&in->cache, in->kept, in->n_kept, in->reference, N_BATCH, N_BATCH, in->shift,
                             own_deviation, losses, 1);
}

static Mat *losses_new(int n_kept) {
    Mat *losses = malloc(N_BATCH * sizeof(Mat));
    assert(losses);
    for (int k = 0; k < N_BATCH; k++) losses[k] = mat_new(n_kept, N_SAMPLES);
    return losses;
}

static void losses_free(Mat *losses) {
    for (int k = 0; k < N_BATCH; k++) mat_free(losses[k]);
    free(losses);
}

/* The largest gap between two sets of loss matrices relative to the largest
   absolute loss of the first. */
static double relative_gap(const Mat *a, const Mat *b, int n_kept) {
    double scale = 0, gap = 0;
    for (int k = 0; k < N_BATCH; k++)
        for (int row = 0; row < n_kept; row++)
            for (int sample = 0; sample < N_SAMPLES; sample++) {
                scale = fmax(scale, fabs((double)AT(a[k], row, sample)));
                gap = fmax(gap, fabs((double)AT(a[k], row, sample) - (double)AT(b[k], row, sample)));
            }
    return gap / scale;
}

int main(void) {
    mkdir("out/tests", 0755);
    FILE *report = fopen(REPORT, "w");
    assert(report && "weighted_bias_corrected_loss_correctness: cannot open the report");
    Inputs in = inputs_new();

    fprintf(report, "1. weights\n");
    double sigma[DIM], weight[DIM], expected_weight[DIM];
    weighted_loss_entry_weights(&in.cache, in.mean_runs, N_MEAN, sigma, weight, omp_get_num_procs());
    reference_weights(&in, expected_weight);
    double weight_sum = 0, worst = 0;
    for (int h = 0; h < DIM; h++) {
        weight_sum += weight[h];
        if (expected_weight[h] > 0) worst = fmax(worst, fabs(weight[h] - expected_weight[h]) / expected_weight[h]);
    }
    fprintf(report, "      largest relative error against the reference %.3e, sum of the weights %.17g\n", worst,
            weight_sum);
    check(report, weight[0] == 0 && weight[1] == 0 && sigma[0] == 0 && sigma[1] == 0,
          "the entries fixed at 0 and at 1 have weight 0");
    check(report, fabs(weight_sum - 1) < 1e-14, "the weights sum to 1");
    check(report, worst < 1e-12, "every other weight matches the reference to 1e-12 relative");

    fprintf(report, "2. loss matrices against the reference\n");
    Mat *expected = losses_new(in.n_kept);
    for (int k = 0; k < N_BATCH; k++)
        for (int row = 0; row < in.n_kept; row++)
            for (int sample = 0; sample < N_SAMPLES; sample++)
                AT(expected[k], row, sample) = (mreal)reference_loss(&in, weight, row, sample, k);
    int thread_counts[2] = { 1, omp_get_num_procs() };
    for (int t = 0; t < 2; t++) {
        Mat *losses = losses_new(in.n_kept);
        weighted_losses(&in, weight, losses, thread_counts[t]);
        double gap = relative_gap(expected, losses, in.n_kept);
        fprintf(report, "      %d thread(s): largest gap relative to the largest loss %.3e\n", thread_counts[t], gap);
        char what[160];
        snprintf(what, sizeof what, "losses match the reference to 1e-10 at %d thread(s)", thread_counts[t]);
        check(report, gap < 1e-10, what);
        losses_free(losses);
    }

    fprintf(report, "3. uniform weights against the unweighted loss\n");
    double uniform[DIM];
    for (int h = 0; h < DIM; h++) uniform[h] = 1.0 / DIM;
    Mat *weighted_uniform = losses_new(in.n_kept), *unweighted = losses_new(in.n_kept);
    weighted_losses(&in, uniform, weighted_uniform, 1);
    unweighted_losses(&in, unweighted);
    double gap = relative_gap(unweighted, weighted_uniform, in.n_kept);
    fprintf(report, "      largest gap relative to the largest loss %.3e\n", gap);
    check(report, gap < 1e-12, "with weights 1 / entries the loss is the unweighted bias-corrected loss");

    fprintf(report, "4. units\n");
    Mat *weighted_before = losses_new(in.n_kept), *weighted_after = losses_new(in.n_kept);
    weighted_losses(&in, weight, weighted_before, 1);
    const int rescaled[2] = { 4, 7 };
    const double factor[2] = { 1024, 0.125 };
    for (int e = 0; e < 2; e++) {
        const int h = rescaled[e];
        for (int sample = 0; sample < N_SAMPLES; sample++) {
            for (int run = 0; run < N_RUNS; run++) response_slot(&in.cache, sample, run)[h] *= (float)factor[e];
            in.shift[sample * DIM + h] *= factor[e];
        }
        for (int k = 0; k < N_BATCH; k++) in.reference[h * N_BATCH + k] *= factor[e];
    }
    double rescaled_sigma[DIM], rescaled_weight[DIM];
    weighted_loss_entry_weights(&in.cache, in.mean_runs, N_MEAN, rescaled_sigma, rescaled_weight, 1);
    weighted_losses(&in, rescaled_weight, weighted_after, 1);
    Mat *unweighted_after = losses_new(in.n_kept);
    unweighted_losses(&in, unweighted_after);
    /* The normaliser sum_j 1 / sigma_j changes, so every weighted loss is
       multiplied by the same ratio of normalisers, read off an entry that was
       not rescaled. */
    const double ratio = rescaled_weight[2] / weight[2];
    for (int k = 0; k < N_BATCH; k++)
        for (int row = 0; row < in.n_kept; row++)
            for (int sample = 0; sample < N_SAMPLES; sample++)
                AT(weighted_before[k], row, sample) *= (mreal)ratio;
    double weighted_change = relative_gap(weighted_before, weighted_after, in.n_kept);
    double unweighted_change = relative_gap(unweighted, unweighted_after, in.n_kept);
    fprintf(report, "      common factor %.6g; largest change relative to the largest loss after it: weighted %.3e, "
                    "unweighted %.3e\n", ratio, weighted_change, unweighted_change);
    check(report, weighted_change < 1e-12, "rescaling two entries multiplies every weighted loss by one factor");
    check(report, unweighted_change > 1e-3, "rescaling two entries changes the unweighted losses otherwise");

    fprintf(report, "%s, %d failure(s)\n", failures ? "FAILED" : "passed", failures);
    fclose(report);
    printf("weighted_bias_corrected_loss_correctness: %s, %d failure(s), report in %s\n",
           failures ? "FAILED" : "passed", failures, REPORT);
    losses_free(expected);
    losses_free(weighted_uniform);
    losses_free(unweighted);
    losses_free(weighted_before);
    losses_free(weighted_after);
    losses_free(unweighted_after);
    free(in.cache.data);
    return failures ? 1 : 0;
}
