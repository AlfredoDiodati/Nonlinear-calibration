#ifndef MONTECARLO_BIAS_CORRECTED_LOSS_H
#define MONTECARLO_BIAS_CORRECTED_LOSS_H

/*
The corrected loss (3.3) of docs/bias_expansion_requirements.md, Section 3,
over a response cache: for run s of configuration i against benchmark d,

    L_is = (1/H) sum_h [ (IR_ish - IR*_dh)^2 - c (IR_ish - IR_bar_ih)^2
                         + b_ih^2 - 2 b_ih (IR_ish - IR*_dh) ]
         = (1/H) sum_h [ (IR_ish - b_ih - IR*_dh)^2 - c (IR_ish - IR_bar_ih)^2 ],

with IR_bar_ih the mean of entry h over the configuration's reference runs,
c = M / (M + 1) for M reference runs, b_ih the configuration's simulation
bias and IR*_dh = IR_dh - b_dh the benchmark's response less its own bias.
The variance term is montecarlo/own_deviation_loss.h's
own_deviation_loss_held_out_mean_deviations; bias_corrected_loss_fill forms
the squared errors with each configuration's responses shifted by its bias
and subtracts that term.
*/

#include "montecarlo/own_deviation_loss.h"

/* The loss matrices of n_batch benchmarks sharing their kept runs. reference
   holds the benchmarks' responses less their own bias, entry by entry,
   reference[h * batch_stride + k]; shift is n_samples x dim, configuration
   i's simulation bias; own_deviation is
   n_samples x n_kept, the variance term of each kept row. losses[k] is
   n_kept x n_samples. */
static inline void bias_corrected_loss_fill(const ResponseCache *cache, const int *kept, int n_kept,
                                            const double *reference, int n_batch, int batch_stride,
                                            const double *shift, const double *own_deviation, Mat *losses,
                                            int n_threads) {
    assert(n_batch >= 1 && n_batch <= batch_stride);
    const int dim = cache->dim, n_samples = cache->n_samples;

    #pragma omp parallel num_threads(n_threads)
    {
        double *sum = malloc((size_t)batch_stride * sizeof(double));
        assert(sum && "bias_corrected_loss: out of memory");
        #pragma omp for schedule(static)
        for (int row = 0; row < n_kept; row++) {
            for (int sample = 0; sample < n_samples; sample++) {
                const float *cell = response_slot(cache, sample, kept[row]);
                const double *bias = shift + (size_t)sample * dim;
                for (int k = 0; k < n_batch; k++) sum[k] = 0;
                for (int h = 0; h < dim; h++) {
                    double x = (double)cell[h] - bias[h];
                    const double *ref = reference + (size_t)h * batch_stride;
                    for (int k = 0; k < n_batch; k++) {
                        double difference = x - ref[k];
                        sum[k] += difference * difference;
                    }
                }
                double variance_term = own_deviation[(size_t)sample * n_kept + row];
                for (int k = 0; k < n_batch; k++) AT(losses[k], row, sample) = (mreal)(sum[k] / dim - variance_term);
            }
        }
        free(sum);
    }
}

#endif /* MONTECARLO_BIAS_CORRECTED_LOSS_H */
