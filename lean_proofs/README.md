# Lean check of docs/new_theory_for_validation.md

Machine-checked proofs of the exact identities in the note. Every theorem depends only on
Lean's standard axioms (propext, Classical.choice, Quot.sound), and no proof uses `sorry` or
`native_decide`. Each file starts with a note on how the note's symbols appear in the code.

## Layout

- `Bias/Losses.lean`: Section 2, expected losses (T1, T3, T5, T6).
- `Bias/FourthMoment.lean`: Section 2, moments of the reference mean ((2.5a), (2.5b)).
- `Bias/BiasFormula.lean`: Section 3, bias of the simulated IRF (B2, B4, B5, B6).
- `Bias/Bootstrap.lean`: Section 4, bias of the data IRF (DB1, DB2, DB3, (4.4)).
- `Bias/StochasticOrder.lean`: O_p(1), Markov's inequality, products and sums of sequences
  tending to zero in probability, and the uniform-integrability step used by B7. Not
  specific to the model; Mathlib has no notion of bounded in probability.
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
- DB3: `DB3_score_at_estimate`, `sum_outer_eq_gram` (Hhat_d = X'X / n), `DB3_control_variate_ols`, `DB3_weighted_normal_equations`.
- (4.4): `eq_4_4_vector`, `eq_4_4` (with the summand of (4.2) equal to g(beta*) - g(L*) for linear g).

Bias/EstimatorVariance.lean
- B7 (3.9): `B7_variance` (T (Var(betahat_T) - Sigma_T) -> 0 entrywise), `B7_mean_tendsto_zero` (sqrt(T) (E betahat_T - beta_0) -> 0); `moment_of_linear_bound` (moment of sqrt(T) delta_1 from that of sqrt(T) s_T(beta_0)).

Bias/Consistency.lean
- B9: `B9_root_T_consistency` (sqrt(T) ||betahat_T - beta_0|| = O_p(1)); `root_error_bound` (the deterministic step); `B9_lipschitz_constant_bounded` (Mbar_T = O_p(1) from E Mbar_T <= C); `lipschitz_of_assumption_C` (the Lipschitz bound on H_T from Assumptions A and C, constant ||R_T(beta_0)|| + rho Mbar_T); `B9_root_T_consistency_of_C` (B9 with Assumption C on R_T in place of the Lipschitz bound on H_T); `average_norm_boundedInProbability` (||R_T(beta_0)|| = O_p(1) from E ||nabla^2 q_t(beta_0)|| <= C, the Markov step from Assumption A).

B1, B3, B4 and B8 in the precise form of `docs/precise_statements_B1_B3_B8.md`:
- B1'(a): `B1_expansion_remainder` (T^(3/2) |rho_T| = O_p(1)).
- B1'(b), (B1.2): `B1_expansion_bias`.
- B1'(c), (B1.3): `B1_exact_bias`, `B1_remainder_rate`; for OLS with linear g, (B1.4) `B1_ols_remainder` and the moment bound `B1_ols_remainder_moment`.
- B3'(a): `B3_expansion_remainder` ((3.6) summed over c, with an O_p(T^(-3/2)) remainder).
- B3'(b), (B3.2): `B3_exact_covariance`.
- B4', (B4.1): `B4_exact_bias_formula`; Sigma replaced by Var(betahat): `sigma_replacement`.
- B8', (B8.1)-(B8.2): `B8_plugin`, applied with `phiPlug` (`Fplug_linear`, `phiPlug_continuousAt`), with hypothesis 2 from `sample_mean_uniformlyToZero` and `uniformlyConsistent_pi`, and hypothesis 3 from `sample_cov_rootM`.

## Assumptions the Lean statements make explicit

- g, the map from the parameter to the statistic, is any function from a finite-dimensional real space to the reals. No statement assumes it gives an impulse response, only the properties listed below (the Taylor bound on a ball, continuity of its gradient and Hessian at beta_0 for B8', and linearity in the least squares results that say so).

- T6 unconditional mean: bhat independent of IR^{d*} (true because the reference runs are independent of the data), E bhat = b, finite second moment of bhat.
- (2.5a), (2.5b): reference runs mutually independent, each with the same mean, variance and fourth central moment, finite fourth moment. Identical distribution is not needed.
- B2, B4: the expansion (1.1)-(1.3) and the identity (3.4) are hypotheses; (3.4) enters without its remainder.
- DB2: only E*[W_tt] = 1 and sum_t q_t(betahat_d) = 0; no independence between bootstrap draws.
- (4.4): X'X and X'WX invertible for the given draw.
- B7: sup_T E||sqrt(T)(betahat_T - beta_0)||^q and sup_T E||sqrt(T) delta_1||^q finite for some q > 2, sqrt(T)(betahat_T - beta_0) - sqrt(T) delta_1 -> 0 in probability (from (1.1), taken as a hypothesis), E delta_1 = 0, measurable random vectors.
- B9: s_T differentiable on a ball around beta_0; Assumption C on that ball with Mbar_T = O_p(1); Assumption B at beta_0 only (a left inverse of H_T(beta_0) with O_p(1) norm); betahat_T a root and consistent; sup_T E(sqrt(T) ||s_T(beta_0)||)^q finite for some q > 0. These match B9 and Proposition D.1 as now written in the note and the full document.
- B1'(a), B3'(a): the O_p(1) inputs of the precise statements (sqrt(T) ||delta_1||, T ||delta_2||, T^(3/2) ||rho^beta||, sqrt(T) ||H_T(beta_0) - H||, sqrt(T) ||R_T(beta_0) - R||); the Taylor bound for g on a ball; for B3, H_T differentiable on a ball with the Lipschitz bound of Assumption C.
- B3'(b): moments of order q > 2 of sqrt(T) times ||H_T(betahat) - H||, ||betahat - beta_0||, ||H_T(beta_0) - H|| and ||delta_1||; the remainder of B3'(a); sqrt(T) ||E betahat - beta_0|| -> 0 (B7); measurability of the random vectors and norms involved. The exact covariance is written as E[(H_T(betahat) - H)(betahat - E betahat)], whose coordinate a is sum_c Cov(H_T(betahat)_ac, betahat_c).
- B1'(c), OLS bound: for T >= 1, E||H_T^{-1}||^3, E(sqrt(T) ||H_T - H||)^6 and E(sqrt(T) ||s_T(beta_0)||)^3 bounded.
- B8': runs pairwise independent across m with the same means, covariances and bounded fourth central moments (hypothesis 3); E|V_{T,m} - v_0| <= e_T -> 0 for each coordinate of (betahat, H_T(betahat), R_T(betahat)) (hypothesis 2); T m_T bounded; T (F(theta_0, m_T) - b_T) -> 0, which is B4'; H invertible and grad g, hess g continuous at beta_0.

## Not checked

T2 and T4 (arguments, not identities); the approximate-moment versions of B1, B3 and B8 in the note, which are replaced by the precise versions above; the orders in the variance reduction of DB2; DB4, DB5 and the design choices. The expansion (1.1) itself (input I2) is a hypothesis for estimators other than least squares; for least squares it is proved (`ols_expansion_orders`). The Taylor bound for a C^3 map g is a hypothesis.
