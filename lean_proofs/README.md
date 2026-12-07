# Lean check of docs/new_theory_for_validation.md

Machine-checked proofs of the exact identities in the note. Every theorem depends only on
Lean's standard axioms (propext, Classical.choice, Quot.sound), and no proof uses `sorry` or
`native_decide`. Each file starts with a note on how the note's symbols appear in the code.

## Layout

- `Bias/Losses.lean`: Section 2, expected losses (T1, T3, T5, T6).
- `Bias/FourthMoment.lean`: Section 2, moments of the reference mean ((2.5a), (2.5b)).
- `Bias/BiasFormula.lean`: Section 3, bias of the simulated IRF (B2, B4, B5, B6).
- `Bias/Bootstrap.lean`: Section 4, bias of the data IRF (DB1, DB2, DB3, (4.4)).
- `Bias/BootstrapOrders.lean`: Section 4, the orders in the variance reduction of DB2.
- `Bias/StochasticOrder.lean`: O_p(1), Markov's inequality, products and sums of sequences
  tending to zero in probability, uniform integrability with Vitali's theorem, and the moment
  condition that implies it. Not specific to the model; Mathlib has no notion of bounded in
  probability.
- `Bias/UniformIntegrability.lean`: the uniform integrability used here is Mathlib's
  `UniformIntegrable W 1 P` (`uniformlyIntegrable_iff_uniformIntegrable`).
- `Bias/EstimatorVariance.lean`: Section 3, variance of the estimator (B7).
- `Bias/Consistency.lean`: Section 3, root-T consistency (B9).
- `Bias/Expansion.lean`: B1'(a) and B3'(a) of `docs/precise_statements_B1_B3_B8.md`, the
  stochastic expansions with O_p(T^(-3/2)) remainders.
- `Bias/ExactCovariance.lean`: B3'(b), T (C_T - C-tilde_T) -> 0 for the exact covariance.
- `Bias/ExactBias.lean`: B1'(b), B1'(c), the OLS remainder (B1.4) and its moment bound, and
  B4', the bias formula with exact moments.
- `Bias/PlugIn.lean`: B8', the plug-in estimator from M reference runs, with probability
  bounds uniform in M or in T; includes the sample-covariance rate (hypothesis 3) and the
  uniform consistency of sample means (hypothesis 2).
- `Bias/LocalProjection.lean`: the conditions of the bias results for the least squares local
  projections the code corrects (`docs/lp_conditions.md`): the exact error and expansion of
  least squares, R_T = 0, the moment reduction and the bound on the state-dependent regressors.
- `Bias/SufficientConditions.lean`: the steps of Section 7.3 of the full document from
  sufficient conditions to (P1) and (P4), and from (P3) and (P4) to hypothesis 2 of B8'.
- `Bias/PlugInEstimator.lean`: the estimator (3.10) is linear in (C, Sigma) with coefficients
  continuous at (beta_0, H, R), the form `B8_plugin` needs.
- `checks/statement_dump.sh`: prints the full statement (`pp.all`) and the axioms of every
  def and theorem in `Bias/`, to `out/lean_proofs/checks/statement_dump.txt` by default.
- `checks/compare_variants.sh`: times every file under two versions of the sources,
  alternating the versions and reversing their order every other round.

## Running

From this folder, with elan on the PATH (`export PATH=$HOME/.elan/bin:$PATH`):

- `lake build` checks every proof. On a machine short of memory, build one module at a time
  (`lake build Bias.Losses`, and so on), since `lake build` runs several Lean processes at once.
- `checks/statement_dump.sh` writes the current statements. A change meant to leave the
  theorems alone must reproduce `out/lean_proofs/checks/statement_dump.txt` byte for byte:
  run the script with another output path and compare with `cmp`.

Each file imports only the Mathlib modules it needs, not all of Mathlib, which makes a check
of one file take about 3 seconds instead of about 70. A proof that later needs another module
fails to compile with an unknown-identifier error; it cannot change what a theorem states.
Which instance Lean picks for some statements depends on the imports, so a change of imports
must also pass the `cmp` above.

## What is proved, by item

The documents state B1(c), B3, B7, B8 and B9 with the properties their proofs use ((P1)-(P5)
in Section 7.3 of `docs/bias_expansion_requirements.md`, and T E rho_T -> 0 in Section 7.4).
Each of these results is proved twice here: a theorem with the property as hypothesis, and a
theorem with the sufficient condition, obtained from the first and a lemma showing that the
sufficient condition implies the property. The pairs are listed below.

Bias/Losses.lean
- T1 (2.1): `T1_expected_naive_loss`. (2.2): `T1_nuisance_rewrite`.
- T3 (2.3): `T3_corrected_loss_unbiased`; target (2.5) without bias terms: `T3_without_bias_terms`.
- T5 (2.4): `T5_expected_square_difference`, `T5_scaled_square_unbiased` (c (IR_k - IRbar)^2 unbiased for sigma^2).
- T5 (2.5): `T5_conditional_gap`; mean zero: `T5_gap_mean_zero`.
- T6 (2.6): `T6_bias_term_gap`; unconditional mean Var(bhat): `T6_unconditional_mean`.
- T6 (2.7): `T6_differential_shift` (+2 e_d (IR_i - IR_k), exact); `T6_minus_sign_is_wrong` (the -2 version is false whenever e_d and IR_i - IR_k are nonzero).

Bias/FourthMoment.lean
- E (IRbar - mu)^2 = sigma^2 / M: `mean_second_moment`.
- (2.5a): `eq_2_5a`. (2.5b): `eq_2_5b`.
- Variance of the gap (2.5) is c^2 times (2.5b): `gap_variance`.
- Squared ratio of the gap's standard deviation to c sqrt(2) sigma^2 / M equals 1 + (kappa - 3) / (2 M): `gap_sd_ratio` (leading-order claim; exact when kappa = 3).
- Sample variance of the M runs: mean sigma2 and variance mu4 / M - sigma2^2 (M - 3) / (M (M - 1)) exactly, (2.5c): `sample_variance_moments`.

Bias/BiasFormula.lean
- B2 (3.2): `B2_second_term`.
- B4 (3.7): `B4_mean_delta2` (from (1.3) and (3.4) without remainder), `B4_algebra`. (3.8): `B4_bias_formula`.
- B5: `B5_scaling_invariance` (H^{-1}(v/2 - C) and delta_1 unchanged), `B5_contract_scales` (v scales), `B5_C_scales` (C scales).
- B6: `B6_ols_score_affine`, `B6_ols_second_derivative_zero` (R_T = 0), `B6_ols_bias` (b = -grad g' H^{-1} C).

Bias/Bootstrap.lean
- DB1: `DB1_expected_counts` (circular block bootstrap, any n, l, K with K l >= n); `DB1_fails_for_moving_block` (n = 3, l = 2, K = 2: E*[W_22] = 1/2).
- DB2: `DB2_control_variate_mean` (E*[L*_b] = betahat_d); (4.3): `DB2_estimator_mean`, for every B.
- DB2, variance reduction: `DB2_summand_orders` (corrected summand O_p(n^-1), plain summand O_p(n^(-1/2)), given the O_p inputs of Kuensch and an O_p(n^-1) curvature term for nonlinear g); `DB2_variance_ratio` (Var*(corrected) <= (8 K / c) / n Var*(plain) for large n, so the ratio of Monte Carlo standard errors is O(n^(-1/2))).
- DB3: `DB3_score_at_estimate`, `sum_outer_eq_gram` (Hhat_d = X'X / n), `DB3_control_variate_ols`, `DB3_weighted_normal_equations`.
- (4.4): `eq_4_4_vector`, `eq_4_4` (with the summand of (4.2) equal to g(beta*) - g(L*) for linear g).

Bias/EstimatorVariance.lean
- B7 (3.9) under (P3), ||sqrt(T) delta_1||^2 and ||sqrt(T)(betahat - beta_0)||^2 uniformly integrable: `B7_variance_of_uniformlyIntegrable` (T (Var(betahat_T) - Sigma_T) -> 0 entrywise), `B7_mean_tendsto_zero_of_uniformlyIntegrable` (sqrt(T) (E betahat_T - beta_0) -> 0).
- B7 under moments of order q > 2: `B7_variance`, `B7_mean_tendsto_zero`; the step from the moments to (P3) is `sq_norm_uniformlyIntegrable_of_moment`; `moment_of_linear_bound` (moment of sqrt(T) delta_1 from that of sqrt(T) s_T(beta_0)).

Bias/Consistency.lean
- B9 under (P2), s_T(beta_0) = O_p(T^(-1/2)): `B9_root_T_consistency_of_score` (sqrt(T) ||betahat_T - beta_0|| = O_p(1)) and `B9_root_T_consistency_of_C_of_score` (with Assumption C on R_T). Under the moment condition (D.2): `B9_root_T_consistency`, `B9_root_T_consistency_of_C`, through Markov's inequality `boundedInProbability_of_moment`.
- B9, other steps: `root_error_bound` (the deterministic step); `B9_lipschitz_constant_bounded` (Mbar_T = O_p(1) from E Mbar_T <= C); `lipschitz_of_assumption_C` (the Lipschitz bound on H_T from Assumptions A and C, constant ||R_T(beta_0)|| + rho Mbar_T); `B9_root_T_consistency_of_C` (B9 with Assumption C on R_T in place of the Lipschitz bound on H_T); `average_norm_boundedInProbability` (||R_T(beta_0)|| = O_p(1) from E ||nabla^2 q_t(beta_0)|| <= C, the Markov step from Assumption A).

B1, B3, B4 and B8 in the precise form of `docs/precise_statements_B1_B3_B8.md`:
- B1'(a): `B1_expansion_remainder` (T^(3/2) |rho_T| = O_p(1)).
- B1'(b), (B1.2): `B1_expansion_bias`.
- B1'(c), (B1.3), under T E rho_T -> 0 (necessary and sufficient): `B1_exact_bias_of_mean_remainder`. Under T E|rho_T| -> 0: `B1_exact_bias`, with the step `tendsto_scaled_mean_of_abs`; `B1_remainder_rate`; for OLS with linear g, (B1.4) `B1_ols_remainder` and the moment bound `B1_ols_remainder_moment`.
- B3'(a) under (P1): `B3_expansion_remainder` ((3.6) summed over c, with an O_p(T^(-3/2)) remainder). With R_T(beta_0) -> R in probability in place of (P1): `B3_expansion_remainder_of_tendsto` (o_p(T^-1) remainder, which is what B3'(b) uses).
- B3'(b), (B3.2), under (P3) and the o_p(T^-1) remainder: `B3_exact_covariance_of_uniformlyIntegrable`. Under moments of order q > 2 and the O_p(T^(-3/2)) remainder: `B3_exact_covariance`, with the step `uniformlyIntegrable_of_le_mul` (Hoelder).
- B4', (B4.1): `B4_exact_bias_formula`; Sigma replaced by Var(betahat): `sigma_replacement`. Both take B1'(c), B3'(b) and B7 as hypotheses, so they need no separate version.
- B8', (B8.1)-(B8.2): `B8_plugin`, applied with `phiPlug` (`Fplug_linear`, `phiPlug_continuousAt`), with hypothesis 2 from `sample_mean_uniformlyToZero` and `uniformlyConsistent_pi`, and hypothesis 3 under (P5) from `sample_cov_rootM_of_second_moments`; under fourth moments from `sample_cov_rootM`, with the step `second_moments_of_fourth` (Cauchy-Schwarz).

Bias/SufficientConditions.lean
- (P1) from covariances of the entries of nabla^2 q_t(beta_0) with |Cov(X_s, X_t)| <= gamma(|s - t|) and sum_k gamma(k) <= Gamma (summable autocovariances, without stationarity), by Chebyshev's inequality: `P1_of_summable_autocovariances`, through `mean_rootT_bounded_of_autocov` (one entry), `sum_lag_le` (each lag occurs at most twice) and `opNorm_le_sum_entries` (operator norm at most the sum of the absolute entries).
- (P4), convergence half, R_T(betahat) -> R in probability, from Assumption C, consistency and R_T(beta_0) -> R in probability: `P4_tendsto`; with (P1) in place of the last: `P4_tendsto_of_P1`. The uniform-integrability half of (P4) is the sufficient condition itself.
- Hypothesis 2 of B8', E|V_T - v_0| -> 0 for one run: for betahat from (P3) (`hyp2_beta`), for H_T(betahat) from sup_T E(sqrt(T) ||H_T(betahat) - H||) finite in (P3) (`hyp2_H`), for R_T(betahat) from (P4) by Vitali's theorem (`hyp2_R`); passed to the sample means of the reference runs by `hyp2_sample_mean`.

## Assumptions the Lean statements make explicit

- g, the map from the parameter to the statistic, is any function from a finite-dimensional real space to the reals. No statement assumes it gives an impulse response, only the properties listed below (the Taylor bound on a ball, continuity of its gradient and Hessian at beta_0 for B8', and linearity in the least squares results that say so).

- T6 unconditional mean: bhat independent of IR^{d*} (true because the reference runs are independent of the data), E bhat = b, finite second moment of bhat.
- (2.5a), (2.5b): reference runs mutually independent, each with the same mean, variance and fourth central moment, finite fourth moment. Identical distribution is not needed.
- B2, B4: the expansion (1.1)-(1.3) and the identity (3.4) are hypotheses; (3.4) enters without its remainder.
- DB2: only E*[W_tt] = 1 and sum_t q_t(betahat_d) = 0; no independence between bootstrap draws.
- DB2 orders: sqrt(n) ||(X'W_bX - X'X)/n||, sqrt(n) ||L*_b - betahat_d|| and ||(X'W_bX/n)^-1|| O_p(1) under the bootstrap (Kuensch, I5). For the variance ratio, orders in probability are not enough: n^2 E*[corrected^2] <= K and n E*[(grad g'(L*_b - betahat_d))^2] >= c > 0.
- (4.4): X'X and X'WX invertible for the given draw.
- B7: sqrt(T)(betahat_T - beta_0) - sqrt(T) delta_1 -> 0 in probability (from (1.1), taken as a hypothesis), E delta_1 = 0, measurable random vectors, and (P3): ||sqrt(T)(betahat_T - beta_0)||^2 and ||sqrt(T) delta_1||^2 uniformly integrable. Sufficient: sup_T E||sqrt(T)(betahat_T - beta_0)||^q and sup_T E||sqrt(T) delta_1||^q finite for some q > 2.
- B9: s_T differentiable on a ball around beta_0; Assumption C on that ball with Mbar_T = O_p(1); Assumption B at beta_0 only (a left inverse of H_T(beta_0) with O_p(1) norm); betahat_T a root and consistent; (P2), sqrt(T) ||s_T(beta_0)|| = O_p(1). Sufficient: sup_T E(sqrt(T) ||s_T(beta_0)||)^q finite for some q > 0. These match B9 and Proposition D.1 as now written in the note and the full document.
- B1'(a), B3'(a): the O_p(1) inputs of the precise statements (sqrt(T) ||delta_1||, T ||delta_2||, T^(3/2) ||rho^beta||, sqrt(T) ||H_T(beta_0) - H||, sqrt(T) ||R_T(beta_0) - R||); the Taylor bound for g on a ball; for B3, H_T differentiable on a ball with the Lipschitz bound of Assumption C.
- B3'(a) without (P1): the same inputs with R_T(beta_0) -> R in probability in place of sqrt(T) ||R_T(beta_0) - R|| = O_p(1).
- B3'(b): (P3), the coordinates of T (H_T(betahat) - H)(betahat - beta_0), T (H_T(beta_0) - H) delta_1 and T R delta_1 delta_1 uniformly integrable and sup_T E(sqrt(T) ||H_T(betahat) - H||) finite; T times the remainder of (A.4) -> 0 in probability; sqrt(T) ||E betahat - beta_0|| -> 0 (B7); measurability of the random vectors involved. Sufficient for (P3): moments of order q > 2 of sqrt(T) times ||H_T(betahat) - H||, ||betahat - beta_0||, ||H_T(beta_0) - H|| and ||delta_1||. The exact covariance is written as E[(H_T(betahat) - H)(betahat - E betahat)], whose coordinate a is sum_c Cov(H_T(betahat)_ac, betahat_c).
- B1'(c), OLS bound: for T >= 1, E||H_T^{-1}||^3, E(sqrt(T) ||H_T - H||)^6 and E(sqrt(T) ||s_T(beta_0)||)^3 bounded.
- B8': runs pairwise independent across m with the same means and covariances, and (P5) for hypothesis 3: the variances of the two variables and of their centred product bounded in T (sufficient: bounded fourth central moments); E|V_{T,m} - v_0| <= e_T -> 0 for each coordinate of (betahat, H_T(betahat), R_T(betahat)) (hypothesis 2); T m_T bounded; T (F(theta_0, m_T) - b_T) -> 0, which is B4'; H invertible and grad g, hess g continuous at beta_0.
- (P1) step: each entry of R_T(beta_0) is the mean T^-1 sum_{t<T} X_t of square-integrable entries X_t of nabla^2 q_t(beta_0), with the covariance bound above. (P4) step: the Lipschitz bound of Assumption C on R_T on a ball, Mbar_T = O_p(1), betahat consistent. Hypothesis 2 step: the reference runs have the distribution of the single run (equal E|V_{T,m} - v_0|); for R_T(betahat), measurable and uniformly integrable entries.

## Not checked

T2 and T4 (arguments, not identities); the approximate-moment versions of B1, B3 and B8 in the note, which are replaced by the precise versions above; DB4, DB5 and the design choices. The expansion (1.1) itself (input I2) is a hypothesis for estimators other than least squares; for least squares it is proved (`ols_expansion_orders`). The Taylor bound for a C^3 map g is a hypothesis.