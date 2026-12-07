#ifndef MONTECARLO_WEIGHTED_BIAS_CORRECTED_LOSS_H
#define MONTECARLO_WEIGHTED_BIAS_CORRECTED_LOSS_H

/*
The corrected loss (3.3) of docs/bias_expansion_requirements.md with the
entries weighted by their inverse response variance instead of averaged: for
run s of configuration i against benchmark d,

    L_is = sum_h w_h [ (IR_ish - b_ih - IR*_dh)^2 - c (IR_ish - IR_bar_ih)^2 ],

    w_h = (1 / sigma_h) / sum_j (1 / sigma_j),

with sigma_h the sample variance of entry h over the M reference runs
(divisor M - 1), averaged over every configuration, c = M / (M + 1),
IR_bar_ih the mean of entry h over configuration i's reference runs, b_ih its
simulation bias and IR*_dh = IR_dh - b_dh the benchmark's response less its own
bias. The weights are the same for every configuration and sum to 1. An entry
equal to one constant in every reference run of every configuration, such as a
horizon-0 response fixed at 0 or 1 by the recursive ordering and the unit
shock, has sigma_h = 0 and weight 0; its loss term is zero in every run.

Given the reference runs the weights are constants, so each loss depends on
its own run only, as the unweighted loss (montecarlo/bias_corrected_loss.h)
does. Rescaling every value of one entry by a constant multiplies every loss
by one common factor, the ratio of the normalisers sum_j 1 / sigma_j, which
changes neither the ordering of the mean losses nor the Seri et al. test
statistic; the unweighted loss gives no such guarantee.
*/

#include "montecarlo/response_cache.h"

/* sigma_h and w_h of every entry from the n_mean runs listed in mean_runs of
   every configuration: sigma[h] the sample variance of entry h, divisor
   n_mean - 1, averaged over the configurations in order, and weight[h] as
   above. An entry constant over all of those runs gets weight 0; an entry
   with sigma_h = 0 that is not one constant, so that it is constant within
   each configuration but differs between them, has no finite weight and
   aborts. */
static inline void weighted_loss_entry_weights(const ResponseCache *cache, const int *mean_runs, int n_mean,
                                               double *sigma, double *weight, int n_threads) {
    assert(n_mean >= 2 && "weighted_loss: a variance needs at least two reference runs");
    const int dim = cache->dim, n_samples = cache->n_samples;
    double *variance = malloc((size_t)n_samples * dim * sizeof(double));
    unsigned char *varies = calloc((size_t)n_samples * dim, 1);
    assert(variance && varies && "weighted_loss: out of memory");
    const float *first = response_slot(cache, 0, mean_runs[0]);

    #pragma omp parallel num_threads(n_threads)
    {
        double *entry_mean = malloc((size_t)dim * sizeof(double));
        assert(entry_mean && "weighted_loss: out of memory");
        #pragma omp for schedule(dynamic)
        for (int sample = 0; sample < n_samples; sample++) {
            double *own = variance + (size_t)sample * dim;
            unsigned char *own_varies = varies + (size_t)sample * dim;
            for (int h = 0; h < dim; h++) entry_mean[h] = 0, own[h] = 0;
            for (int row = 0; row < n_mean; row++) {
                const float *cell = response_slot(cache, sample, mean_runs[row]);
                for (int h = 0; h < dim; h++) {
                    entry_mean[h] += (double)cell[h];
                    if (cell[h] != first[h]) own_varies[h] = 1;
                }
            }
            for (int h = 0; h < dim; h++) entry_mean[h] /= n_mean;
            for (int row = 0; row < n_mean; row++) {
                const float *cell = response_slot(cache, sample, mean_runs[row]);
                for (int h = 0; h < dim; h++) {
                    double deviation = (double)cell[h] - entry_mean[h];
                    own[h] += deviation * deviation;
                }
            }
            for (int h = 0; h < dim; h++) own[h] /= n_mean - 1;
        }
        free(entry_mean);
    }

    double inverse_sum = 0;
    for (int h = 0; h < dim; h++) {
        int constant = 1;
        sigma[h] = 0;
        for (int sample = 0; sample < n_samples; sample++) {
            sigma[h] += variance[(size_t)sample * dim + h];
            if (varies[(size_t)sample * dim + h]) constant = 0;
        }
        sigma[h] /= n_samples;
        if (constant) {
            weight[h] = 0;
            continue;
        }
        if (!(sigma[h] > 0)) {
            fprintf(stderr, "weighted_loss: entry %d has zero variance in every configuration but is not one "
                            "constant across them, so its weight is not finite\n", h);
            assert(0 && "weighted_loss: an entry with zero variance differs between configurations");
        }
        weight[h] = 1 / sigma[h];
        inverse_sum += weight[h];
    }
    assert(inverse_sum > 0 && "weighted_loss: every entry is constant");
    for (int h = 0; h < dim; h++) weight[h] /= inverse_sum;
    free(variance);
    free(varies);
}

/* The weighted variance term, S/(S+1) sum_h w_h (IR_ish - IR_bar_ih)^2, for
   every configuration i and every run s listed in deviation_runs, with
   IR_bar_ih the mean of entry h over the S runs listed in mean_runs, none of
   which may be in deviation_runs. Written to
   own_deviation[i * n_deviation + row] for the run deviation_runs[row]. */
static inline void weighted_loss_deviations(const ResponseCache *cache, const int *mean_runs, int n_mean,
                                            const int *deviation_runs, int n_deviation, const double *weight,
                                            double *own_deviation, int n_threads) {
    assert(n_mean >= 1 && "weighted_loss: a mean needs at least one run");
    const int dim = cache->dim;
    const double scale = (double)n_mean / (n_mean + 1);

    #pragma omp parallel num_threads(n_threads)
    {
        double *entry_mean = malloc((size_t)dim * sizeof(double));
        assert(entry_mean && "weighted_loss: out of memory");
        #pragma omp for schedule(dynamic)
        for (int sample = 0; sample < cache->n_samples; sample++) {
            for (int h = 0; h < dim; h++) entry_mean[h] = 0;
            for (int row = 0; row < n_mean; row++) {
                const float *cell = response_slot(cache, sample, mean_runs[row]);
                for (int h = 0; h < dim; h++) entry_mean[h] += (double)cell[h];
            }
            for (int h = 0; h < dim; h++) entry_mean[h] /= n_mean;

            for (int row = 0; row < n_deviation; row++) {
                const float *cell = response_slot(cache, sample, deviation_runs[row]);
                double sum = 0;
                for (int h = 0; h < dim; h++) {
                    double deviation = (double)cell[h] - entry_mean[h];
                    sum += weight[h] * deviation * deviation;
                }
                own_deviation[(size_t)sample * n_deviation + row] = scale * sum;
            }
        }
        free(entry_mean);
    }
}

/* The loss matrices of n_batch benchmarks sharing their kept runs, with the
   layout of montecarlo/bias_corrected_loss.h's bias_corrected_loss_fill:
   reference[h * batch_stride + k] the benchmarks' responses less their own
   bias, shift n_samples x dim the simulation biases, own_deviation
   n_samples x n_kept the weighted variance term of each kept row, losses[k]
   n_kept x n_samples. */
static inline void weighted_loss_fill(const ResponseCache *cache, const int *kept, int n_kept, const double *reference,
                                      int n_batch, int batch_stride, const double *shift, const double *weight,
                                      const double *own_deviation, Mat *losses, int n_threads) {
    assert(n_batch >= 1 && n_batch <= batch_stride);
    const int dim = cache->dim, n_samples = cache->n_samples;

    #pragma omp parallel num_threads(n_threads)
    {
        double *sum = malloc((size_t)batch_stride * sizeof(double));
        assert(sum && "weighted_loss: out of memory");
        #pragma omp for schedule(static)
        for (int row = 0; row < n_kept; row++) {
            for (int sample = 0; sample < n_samples; sample++) {
                const float *cell = response_slot(cache, sample, kept[row]);
                const double *bias = shift + (size_t)sample * dim;
                for (int k = 0; k < n_batch; k++) sum[k] = 0;
                for (int h = 0; h < dim; h++) {
                    const double x = (double)cell[h] - bias[h], w = weight[h];
                    const double *ref = reference + (size_t)h * batch_stride;
                    for (int k = 0; k < n_batch; k++) {
                        double difference = x - ref[k];
                        sum[k] += w * difference * difference;
                    }
                }
                double variance_term = own_deviation[(size_t)sample * n_kept + row];
                for (int k = 0; k < n_batch; k++) AT(losses[k], row, sample) = (mreal)(sum[k] - variance_term);
            }
        }
        free(sum);
    }
}

#endif /* MONTECARLO_WEIGHTED_BIAS_CORRECTED_LOSS_H */
