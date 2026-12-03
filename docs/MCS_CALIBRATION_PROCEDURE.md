# The Model Confidence Set validation procedure

How this project decides which ABM configurations cannot be told apart from
the one closest to a benchmark series. A configuration, a "CoP" (Configuration
of Parameters), is one row of the parameter design in
`out/simulation/abm_system_design.csv`, simulated for 1000 replicates under the seeds
1 to 1000 and named `cop_0001` to `cop_1000`; `docs/ABM_SYSTEM_SIMULATION.md`
describes the design. The same procedure runs in two places, and only the
benchmark differs between them:

- the empirical validation, where the benchmark is the US data;
- the Monte Carlo experiment, where every simulated run of every configuration
  is the benchmark in turn, so its configuration is known, described in
  `docs/MONTECARLO_VALIDATION.md`.

In short: fit an auxiliary model to the benchmark and to every simulated
replicate of every configuration, turn each fit into its impulse response
function, and measure each replicate's distance from the benchmark's response
by the squared error at each entry of the response minus the configuration's
estimated variance of that entry, averaged over the entries. Then run the
Model Confidence Set of Hansen, Lunde and Nason (2011) over the
configurations, one model per configuration and one observation per
replicate. The auxiliary models are the linear local projection and the
state-dependent local projection with its two states' responses stacked into
one vector. The sections below give the reasons and the settings.

## Status: the empirical validation is behind the Monte Carlo

The Monte Carlo ran this procedure in `montecarlo/true_configuration_recovery.c`, since removed (in the git history).
The empirical validation on the US data does not yet, and will be brought up
to date once the Monte Carlo is finished. Both ran earlier with the naive loss, the mean
absolute error between response vectors with no variance correction; that
code and its outputs are under `old/naive_mae_loss/`, and
`docs/OLD_NAIVE_MAE_LOSS.md` documents it. Beyond the loss, those two runs
differed in this:

- The Monte Carlo ran both auxiliary models above, plus each state of the
  state-dependent local projection on its own, four response vectors in all.
- The empirical validation ran the linear local projection and each state
  separately (`docs/OLD_ABM_SYSTEM_LP_VALIDATION.md`). The confidence set over
  both states stacked was not computed on the US data.
- The Monte Carlo used 2000 bootstrap resamples per confidence set, the
  empirical validation 10000.

Everything below holds for both unless it says otherwise.

## The steps

Notation: $d$ is the benchmark, $i$ a configuration, $s = 1, \dots, n$ the
replicates of a configuration that enter the confidence set, and
$h = 1, \dots, K$ the entries of the stacked response vector, every response
at every horizon. On the US data $n = 1000$; in the Monte Carlo $n = 999$,
since the benchmark's run index is held out of every configuration
(`docs/MONTECARLO_VALIDATION.md`, "What is held out, and why").

1. Fit the auxiliary model to the benchmark and to every simulated replicate,
   with the same specification.
2. Compute each fit's impulse response function.
3. Stack every response at every horizon into one vector per fit,
   $\widehat{IR}_{d}$ for the benchmark and $\widehat{IR}_{is}$ for replicate
   $s$ of configuration $i$.
4. For each configuration and entry, estimate the variance of the response
   across the configuration's $n$ replicates,
   $$
   \hat\sigma^2_{ih} = \frac{1}{n-1} \sum_{s=1}^{n} \left( \widehat{IR}_{ish} - \overline{IR}_{ih} \right)^2,
   \qquad
   \overline{IR}_{ih} = \frac{1}{n} \sum_{s=1}^{n} \widehat{IR}_{ish}.
   $$
   The replicates are exactly the rows of the loss matrix, so in the Monte
   Carlo the benchmark's run is never among them.
5. The loss of a replicate is the squared error minus that variance, averaged
   over the entries:
   $$
   L^*_{is} = \frac{1}{K} \sum_{h=1}^{K} L^*_{ish},
   \qquad
   L^*_{ish} = \left( \widehat{IR}_{ish} - \widehat{IR}_{dh} \right)^2 - \hat\sigma^2_{ih}.
   $$
6. Run the Model Confidence Set over the configurations on the per-replicate
   losses $L^*_{is}$. The losses are not averaged first: the confidence set
   estimates the sampling variance of each configuration's mean loss from its
   repeated observations, and an averaged number has none.

A loss $L^*_{is}$ can be negative. The confidence set reads only differences
between configurations' losses, so this changes nothing. The subtracted term
is the same for every replicate of a configuration, so it moves the
configuration's mean loss and leaves the bootstrap variance of that mean
unchanged; the bootstrap treats $\hat\sigma^2_{ih}$ as known.

`simulation/abm_system_fit_lp.c` does step 1. The confidence
set's test statistic is standardised by a nonparametric bootstrap of the
resampled mean loss (Hansen, Lunde and Nason's own estimator,
`MCS_VARIANCE_BOOTSTRAP` in et_al's `mcs.h`), so no normality of the mean
losses is assumed.

## Why the variance correction

Let
$$
L_{ih} = \left( \widehat{IR}_{ih} - \widehat{IR}_{dh} \right)^2
$$
be the squared error between the IRF fitted on the validation data $d$ and
the simulated series of CoP $i$ at horizon $h$, where $h$ runs over every
entry of the stacked response vector. Here no distinction is made between
auxiliary models, since the argument is common to all of them; moreover in
practice there would also be an index for the simulation, but to reduce the
verbosity of the notation it is omitted. The issue is also there with the
mean absolute error, but the math is more tedious.

Then the Model Confidence Set builds the following statistic for two CoPs $i$
and $j$:
$$
d_{ijh} = L_{ih} - L_{jh}.
$$

Now the IRFs are estimates. Each simulated one is the true response plus an
estimation error,
$$
\widehat{IR}_{ish} = IR_{ih} + \varepsilon_{ish},
$$
where the error $\varepsilon_{ish}$ has finite-sample mean $b_{ih}$ and
variance $\sigma^2_{ih}$. At the sample sizes a simulation model can produce
the estimator is not centred at the true response, so $b_{ih}$ is not zero in
general. The expectation estimated, conditional on the benchmark's estimate,
is
$$
E\left[ d_{ijh} \mid \widehat{IR}_d \right]
= IR_{ih}^2 - IR_{jh}^2 - 2\, \widehat{IR}_{dh} \left( IR_{ih} - IR_{jh} \right) + N_{ijh},
$$
where $N_{ijh}$ collects the nuisance terms that come from the finite-sample
bias and variance of the estimator:
$$
N_{ijh} = \sigma^2_{ih} - \sigma^2_{jh}
+ b_{ih} \left( b_{ih} + 2\, IR_{ih} - 2\, \widehat{IR}_{dh} \right)
- b_{jh} \left( b_{jh} + 2\, IR_{jh} - 2\, \widehat{IR}_{dh} \right).
$$
The Model Confidence Set finds an estimator of this expectation by bootstrap. Note that
since the noise on the real data cannot be removed, it has to be included,
but this is not too much of a problem: assuming the auxiliary model is
consistently estimated, $\widehat{IR}_d$ will asymptotically converge to the
true IRF.

The actual problem is in $N_{ijh}$, which relates to the estimation error of
the simulations, not their vicinity to the calibration data. Therefore, the
Model Confidence Set could favour a model whose IRF is far from the data's but
whose estimates are much less noisy, or whose estimator's bias moves its mean
towards the data, giving a biased confidence set. Under mild conditions both
$b_{ih}$ and $\sigma^2_{ih}$ go to zero as the sample grows (Blasques, 2019,
Theorem 8.3), but many simulation models can only generate moderate sample
sizes, because of computational cost or numerical stability, so neither can be
assumed away.

To solve the issue, the variance of the IRF is estimated first:
$$
\hat\sigma^2_{ih} = \frac{1}{n-1} \sum_{s=1}^{n} \left( \widehat{IR}_{ish} - \overline{IR}_{ih} \right)^2,
$$
where the index $s$ denotes the simulation, $i$ the CoP and $h$ the horizon,
and $\overline{IR}_{ih}$ is the sample mean IRF of CoP $i$. Then let
$$
L^*_{ish} = L_{ish} - \hat\sigma^2_{ih},
$$
where $L_{ish}$ is the loss $L_{ih}$ above for simulation $s$. Since
$E[L_{ish} \mid \widehat{IR}_d] = (IR_{ih} + b_{ih} - \widehat{IR}_{dh})^2 + \sigma^2_{ih}$
and $\hat\sigma^2_{ih}$ is unbiased for $\sigma^2_{ih}$, the expectation of
$L^*_{ish}$ is the distance term $(IR_{ih} + b_{ih} - \widehat{IR}_{dh})^2$
alone. The rest of the procedure (aggregating the horizons, the Model
Confidence Set) follows the same pattern. Note that in the Monte Carlo setting
specifically, the validation data must not be included in the computation of
$\hat\sigma^2_{ih}$.

The correction removes the variance terms of $N_{ijh}$ and leaves the bias
terms: the corrected loss measures the distance between the benchmark and the
mean of the estimator, $IR_{ih} + b_{ih}$, not the true response $IR_{ih}$.
This does not move the minimum away from the configuration that generated the
benchmark, provided the benchmark is estimated with the same auxiliary model
on a series of the same length as the simulations. If the benchmark comes from
CoP $k$, its estimate also has mean $IR_{kh} + b_{kh}$, and averaging over the
benchmark's estimation error as well,
$$
E\left[ \left( IR_{ih} + b_{ih} - \widehat{IR}_{dh} \right)^2 \right]
= \left( IR_{ih} + b_{ih} - IR_{kh} - b_{kh} \right)^2 + \mathrm{Var}\left( \widehat{IR}_{dh} \right),
$$
which is smallest at $i = k$ and at any CoP whose estimator has the same mean.
The bias terms change the distances between the other configurations, not
which one is closest in expectation. In the Monte Carlo the benchmark is a simulated run, so
the condition holds by construction; on the US data it requires the simulated
series to have the length of the data.

The documentation of the naive procedure, with the mean absolute error and no
variance correction, was moved to `docs/OLD_NAIVE_MAE_LOSS.md`.

## Squared error, not absolute error

The variance correction is easier to apply under squared error. There the
estimation noise of the simulated responses enters the expected loss as a
separate additive term, $\sigma^2_{ih}$, and subtracting its estimate removes
it. Under absolute error the noise does not separate from the distance to the
data, so subtracting an estimate of it does not remove it.

## Why the comparison object is the impulse response, not the fitted parameters

Two fits with different coefficients can imply nearly identical
dynamics, and two with similar coefficients can imply very different ones. The
coordinates of the parameter vector also differ in units and scale by orders
of magnitude, so a distance between parameter vectors is mostly a distance in
whichever coordinate is largest. The impulse response is what says whether two
fitted models behave alike, and it is in the units of the data.

The compared vector is the response of each of the five series to a
unit shock in each, recursively identified, at horizons 0 to 15: 5 x 16 x 5 =
400 numbers per model, 800 for the two states stacked.
`docs/MONTECARLO_VALIDATION.md`, "The local projections", gives every setting.

A fit can have no response, when the VAR behind the shocks has no Cholesky
factor or the data hold a NaN, and a response can come back non-finite. Either
way the cell is counted as missing, and a replicate with a missing cell is
dropped from every configuration's column, because et_al's `mcs` requires a
loss matrix with no holes; it is then left out of every $\hat\sigma^2_{ih}$ as
well. On the design experiment no cell was missing under either local
projection.

## Grouping: one model per configuration

Each configuration contributes one column to the loss matrix, and each row is
one replicate. One confidence set runs over all columns at once: 1000 models
against $n$ observations, 1000 on the US data and 999 in the Monte Carlo.

## Confidence set settings

- `stat = MCS_TR`, the range statistic: every pairwise difference of mean
  losses, scaled by its bootstrap standard deviation; a round rejects when the
  largest of them is too large. et_al's default, `MCS_TMAX`, compares each
  model with the average of the models still in the set; it was run alongside
  as a check under the naive loss, `docs/OLD_ABM_SYSTEM_MCS_VALIDATION.md`,
  "Does the statistic matter".
- `block_length = 1`: the replicates are independent simulations, not a time
  series, so the bootstrap resamples single replicates.
- `variance = MCS_VARIANCE_BOOTSTRAP`, as above.
- `bootstrap = 10000` in the empirical validation, five times et_al's default
  of 2000, so a round's p-value is resolved to 1/10000; 2000 in the Monte
  Carlo. The resamples are drawn once and reused in every elimination round.
- `alpha = 0.05`, seed 123, stream 0.

At 1000 models `MCS_TR` compares 499,500 pairs. et_al's `mcs` keeps one
resampled mean per model and forms each pair's difference from two of them,
and one confidence set over the design takes seconds.

