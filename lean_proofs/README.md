# Lean check of docs/new_theory_for_validation.md

Machine-checked proofs of the exact identities in the note. Every theorem depends only on
Lean's standard axioms (propext, Classical.choice, Quot.sound), and no proof uses `sorry` or
`native_decide`. Each file starts with a note on how the note's symbols appear in the code.

## Layout

- `Bias/Losses.lean`: Section 2, expected losses (T1, T3, T5, T6).
- `Bias/FourthMoment.lean`: Section 2, moments of the reference mean ((2.5a), (2.5b)).
- `Bias/BiasFormula.lean`: Section 3, bias of the simulated IRF (B2, B4, B5, B6).
- `Bias/Bootstrap.lean`: Section 4, bias of the data IRF (DB1, DB2, DB3, (4.4)).
- `checks/statement_dump.sh`: prints the full statement (`pp.all`) and the axioms of every
  def and theorem in `Bias/`, to `out/lean_proofs/checks/statement_dump.txt` by default.
- `checks/compare_variants.sh`: times the four files under two versions of the sources,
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

## Assumptions the Lean statements make explicit

- T6 unconditional mean: bhat independent of IR^{d*} (true because the reference runs are independent of the data), E bhat = b, finite second moment of bhat.
- (2.5a), (2.5b): reference runs mutually independent, each with the same mean, variance and fourth central moment, finite fourth moment. Identical distribution is not needed.
- B2, B4: the expansion (1.1)-(1.3) and the identity (3.4) are hypotheses; (3.4) enters without its remainder.
- DB2: only E*[W_tt] = 1 and sum_t q_t(betahat_d) = 0; no independence between bootstrap draws.
- (4.4): X'X and X'WX invertible for the given draw.

## Not checked

T2 and T4 (arguments, not identities); Var(sigma-hat^2) = (kappa - 1) sigma^4 / M + O(M^-2) in T5; B1, B3, B7, B8, B9 and the orders in the variance reduction of DB2, which are limit or approximate-moment statements; DB4, DB5 and the design choices.
