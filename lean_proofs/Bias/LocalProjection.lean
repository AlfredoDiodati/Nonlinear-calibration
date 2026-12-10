import Bias.ExactCovariance
import Bias.ExactBias

/-!
The conditions of the bias results checked for the local projections the code estimates
(docs/lp_conditions.md). Both the linear and the state-dependent projection are least squares
at every horizon, with the score s_T(beta) = H_T beta - c_T affine in beta, H_T = X'X / T not
depending on beta, and the response map g linear in the coefficients because the shock matrix
d is held fixed. For such an estimator:

- the expansion (1.1) is an exact identity, so it holds with no appeal to Bao and Ullah (2007)
  once H_T^{-1}, sqrt(T)(H_T - H) and sqrt(T) s_T(beta_0) are O_p(1)
  (`ols_expansion_orders`);
- Assumption C holds with Mbar_T = 0 and R_T = 0 (`ols_hessian_constant`);
- the moment bound on sqrt(T)(betahat - beta_0) that B3, B7 and B8 assume follows from moments of
  ||H_T^{-1}|| and of sqrt(T) ||s_T(beta_0)|| (`ols_moment_reduction`);
- the state-dependent regressors, (1 - F) y and F y with 0 <= F <= 1, are bounded entry by entry
  by the linear ones (`weight_split_le`), so their moment conditions reduce to the linear ones.

How the objects appear here: `HT T ω` is H_T and `HTinv T ω` a left inverse of it, `H` and `Hinv`
the population matrix and its inverse, `s T ω` is s_T(beta_0), all as continuous linear maps or
vectors on R^p with the sup norm.
-/

open MeasureTheory Filter Topology

namespace Bias

variable {p : ℕ}

local notation "E" => Fin p → ℝ

/-- The least squares error: with the affine score s(beta) = H_T beta - c, a root betahat and a
left inverse of H_T, betahat - beta_0 = -H_T^{-1} s(beta_0) exactly. -/
theorem ols_estimator_error (HT HTinv : E →L[ℝ] E) (hHT : ∀ v, HTinv (HT v) = v) (c β0 βhat : E)
    (hroot : HT βhat - c = 0) : βhat - β0 = -HTinv (HT β0 - c) := by
  have : HT (βhat - β0) = -(HT β0 - c) := by
    rw [map_sub]; rw [sub_eq_zero] at hroot; rw [hroot]; abel
  rw [← hHT (βhat - β0), this, map_neg]

/-- For least squares H_T(beta) does not depend on beta, so H_T has derivative 0 everywhere and
satisfies the Lipschitz bound of Assumption C with Mbar_T = 0, since R_T(beta) - R_T(beta_0) = 0: the
hypothesis `hderiv` of `B3_expansion_remainder` with R_T = 0, and `hlip` with both sides 0. -/
theorem ols_hessian_constant (HT : E →L[ℝ] E) (β : E) :
    HasFDerivAt (fun _ : E => HT) (0 : E →L[ℝ] E →L[ℝ] E) β :=
  hasFDerivAt_const HT β

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- (1.1) for least squares. With delta_1 = -H^{-1} s, delta_2 = -H^{-1} (H_T - H) delta_1 and
betahat - beta_0 = -H_T^{-1} s, if ||H_T^{-1}||, sqrt(T) ||H_T - H|| and sqrt(T) ||s|| are O_p(1),
then sqrt(T) ||delta_1||, T ||delta_2|| and T^(3/2) ||betahat - beta_0 - delta_1 - delta_2|| are
O_p(1). These are the inputs of `B1_expansion_remainder`; for `B3_expansion_remainder`, root-T
consistency follows from the first and the last two together (`bounded_scaled_increment`). -/
theorem ols_expansion_orders (HT HTinv : ℕ → Ω → (E →L[ℝ] E)) (H Hinv : E →L[ℝ] E)
    (hHT : ∀ T ω v, HTinv T ω (HT T ω v) = v) (hH : ∀ v, H (Hinv v) = v) (s : ℕ → Ω → E)
    (hinv : BoundedInProbability P fun T ω => ‖HTinv T ω‖)
    (hG0 : BoundedInProbability P fun T ω => Real.sqrt T * ‖HT T ω - H‖)
    (hs : BoundedInProbability P fun T ω => Real.sqrt T * ‖s T ω‖) :
    BoundedInProbability P (fun T ω => Real.sqrt T * ‖-Hinv (s T ω)‖) ∧
    BoundedInProbability P (fun (T : ℕ) ω => (T : ℝ) * ‖-Hinv ((HT T ω - H) (-Hinv (s T ω)))‖) ∧
    BoundedInProbability P (fun (T : ℕ) ω => (T : ℝ) * Real.sqrt T *
      ‖-HTinv T ω (s T ω) - (-Hinv (s T ω)) - (-Hinv ((HT T ω - H) (-Hinv (s T ω))))‖) := by
  have hc : ∀ c : ℝ, BoundedInProbability P fun (_ : ℕ) (_ : Ω) => c :=
    fun c => boundedInProbability_const c
  have hs0 : ∀ (T : ℕ) (ω : Ω), 0 ≤ Real.sqrt T * ‖s T ω‖ := fun T ω => by positivity
  have hg0 : ∀ (T : ℕ) (ω : Ω), 0 ≤ Real.sqrt T * ‖HT T ω - H‖ := fun T ω => by positivity
  have hT2 : ∀ T : ℕ, (T : ℝ) = Real.sqrt T * Real.sqrt T := fun T =>
    (Real.mul_self_sqrt (Nat.cast_nonneg T)).symm
  refine ⟨?_, ?_, ?_⟩
  · -- sqrt(T) ||delta_1|| <= ||H^{-1}|| sqrt(T) ||s||.
    refine boundedInProbability_mono (fun T ω => ?_)
      (boundedInProbability_mul hs0 (hc ‖Hinv‖) hs)
    rw [norm_neg]
    calc Real.sqrt T * ‖Hinv (s T ω)‖ ≤ Real.sqrt T * (‖Hinv‖ * ‖s T ω‖) :=
          mul_le_mul_of_nonneg_left (Hinv.le_opNorm _) (Real.sqrt_nonneg _)
      _ = ‖Hinv‖ * (Real.sqrt T * ‖s T ω‖) := by ring
  · -- T ||delta_2|| <= ||H^{-1}||^2 (sqrt(T) ||H_T - H||) (sqrt(T) ||s||).
    refine boundedInProbability_mono (fun T ω => ?_)
      (boundedInProbability_mul hs0 (boundedInProbability_mul hg0 (hc (‖Hinv‖ ^ 2)) hG0) hs)
    simp only [map_neg, norm_neg]
    have n1 := Hinv.le_opNorm ((HT T ω - H) (Hinv (s T ω)))
    have n2 := (HT T ω - H).le_opNorm (Hinv (s T ω))
    have n3 := Hinv.le_opNorm (s T ω)
    have hb : ‖Hinv ((HT T ω - H) (Hinv (s T ω)))‖ ≤ ‖Hinv‖ * (‖HT T ω - H‖ * (‖Hinv‖ * ‖s T ω‖)) :=
      n1.trans (by gcongr; exact n2.trans (by gcongr))
    calc (T : ℝ) * ‖Hinv ((HT T ω - H) (Hinv (s T ω)))‖
        ≤ (T : ℝ) * (‖Hinv‖ * (‖HT T ω - H‖ * (‖Hinv‖ * ‖s T ω‖))) :=
          mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg T)
      _ = ‖Hinv‖ ^ 2 * (Real.sqrt T * ‖HT T ω - H‖) * (Real.sqrt T * ‖s T ω‖) := by
          linear_combination (‖Hinv‖ ^ 2 * ‖HT T ω - H‖ * ‖s T ω‖) * hT2 T
  · -- With the exact least squares remainder,
    -- T^(3/2) ||rho|| <= ||H_T^{-1}|| ||H^{-1}||^2 (sqrt(T) ||H_T - H||)^2 sqrt(T) ||s||.
    have hn0 : ∀ (T : ℕ) (ω : Ω), 0 ≤ ‖HTinv T ω‖ := fun T ω => norm_nonneg _
    refine boundedInProbability_mono (fun T ω => ?_)
      (boundedInProbability_mul hs0 (boundedInProbability_mul hg0 (boundedInProbability_mul hg0
        (boundedInProbability_mul hn0 (hc (‖Hinv‖ ^ 2)) hinv) hG0) hG0) hs)
    rw [B1_ols_remainder (HT T ω) H (HTinv T ω) Hinv (hHT T ω) hH (s T ω), norm_neg]
    have n1 := (HTinv T ω).le_opNorm ((HT T ω - H) (Hinv ((HT T ω - H) (Hinv (s T ω)))))
    have n2 := (HT T ω - H).le_opNorm (Hinv ((HT T ω - H) (Hinv (s T ω))))
    have n3 := Hinv.le_opNorm ((HT T ω - H) (Hinv (s T ω)))
    have n4 := (HT T ω - H).le_opNorm (Hinv (s T ω))
    have n5 := Hinv.le_opNorm (s T ω)
    have hb : ‖HTinv T ω ((HT T ω - H) (Hinv ((HT T ω - H) (Hinv (s T ω)))))‖
        ≤ ‖HTinv T ω‖ * (‖HT T ω - H‖ * (‖Hinv‖ * (‖HT T ω - H‖ * (‖Hinv‖ * ‖s T ω‖)))) :=
      n1.trans (by gcongr; exact n2.trans (by gcongr; exact n3.trans (by
        gcongr; exact n4.trans (by gcongr))))
    have hT3 : (T : ℝ) * Real.sqrt T = Real.sqrt T * Real.sqrt T * Real.sqrt T := by rw [← hT2 T]
    calc (T : ℝ) * Real.sqrt T * ‖HTinv T ω ((HT T ω - H) (Hinv ((HT T ω - H) (Hinv (s T ω)))))‖
        ≤ (T : ℝ) * Real.sqrt T * (‖HTinv T ω‖ * (‖HT T ω - H‖ * (‖Hinv‖ * (‖HT T ω - H‖
          * (‖Hinv‖ * ‖s T ω‖))))) := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = ‖Hinv‖ ^ 2 * ‖HTinv T ω‖ * (Real.sqrt T * ‖HT T ω - H‖)
          * (Real.sqrt T * ‖HT T ω - H‖) * (Real.sqrt T * ‖s T ω‖) := by rw [hT3]; ring

omit [IsProbabilityMeasure P] in
/-- The moment bound of B3, B7 and B8 for least squares: sqrt(T) ||betahat - beta_0|| <=
||H_T^{-1}|| sqrt(T) ||s_T(beta_0)||, so E(sqrt(T) ||betahat - beta_0||)^q is at most
(E||H_T^{-1}||^(2q) + E(sqrt(T) ||s_T(beta_0)||)^(2q)) / 2. The moments of order q of the
estimator error follow from moments of order 2q of the inverse Gram matrix and of the scaled
score. -/
theorem ols_moment_reduction (U X Z : Ω → ℝ) {q : ℝ} (hq : 0 ≤ q) (hU : Measurable U)
    (hU0 : ∀ ω, 0 ≤ U ω) (hX0 : ∀ ω, 0 ≤ X ω) (hZ0 : ∀ ω, 0 ≤ Z ω) (hle : ∀ ω, U ω ≤ X ω * Z ω)
    (hX : Integrable (fun ω => X ω ^ (2 * q)) P) (hZ : Integrable (fun ω => Z ω ^ (2 * q)) P) :
    Integrable (fun ω => U ω ^ q) P ∧
    ∫ ω, U ω ^ q ∂P ≤ (∫ ω, X ω ^ (2 * q) ∂P + ∫ ω, Z ω ^ (2 * q) ∂P) / 2 := by
  have hpt : ∀ ω, U ω ^ q ≤ (X ω ^ (2 * q) + Z ω ^ (2 * q)) / 2 := fun ω =>
    (Real.rpow_le_rpow (hU0 ω) (hle ω) hq).trans
      (mul_rpow_le_half_sum (X ω) (Z ω) q (hX0 ω) (hZ0 ω))
  obtain ⟨hi, hint⟩ := integrable_of_nonneg_le (hU.pow_const q) ((hX.add hZ).div_const 2)
    (fun ω => Real.rpow_nonneg (hU0 ω) q) hpt
  refine ⟨hi, hint.trans (le_of_eq ?_)⟩
  have hsum : Integrable (fun ω => X ω ^ (2 * q) + Z ω ^ (2 * q)) P := hX.add hZ
  have hdiv : ∫ ω, (X ω ^ (2 * q) + Z ω ^ (2 * q)) / 2 ∂P
      = (∫ ω, X ω ^ (2 * q) ∂P + ∫ ω, Z ω ^ (2 * q) ∂P) / 2 := by
    rw [integral_div, integral_add hX hZ]
  exact hdiv

/-- The state-dependent regressors are the linear ones multiplied by the weights 1 - F and F,
with 0 <= F <= 1, so each is at most the corresponding linear regressor in absolute value. Any
moment bound on the linear regressors, and on products of them, holds for the state-dependent
ones. -/
theorem weight_split_le (F a : ℝ) (hF0 : 0 ≤ F) (hF1 : F ≤ 1) :
    |(1 - F) * a| ≤ |a| ∧ |F * a| ≤ |a| := by
  refine ⟨?_, ?_⟩
  · rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - F)]
    nlinarith [abs_nonneg a]
  · rw [abs_mul, abs_of_nonneg hF0]
    nlinarith [abs_nonneg a]

end Bias
