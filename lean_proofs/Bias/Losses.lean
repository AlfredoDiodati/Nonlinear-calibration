import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Independence.Integration

/-!
Items T1, T3, T5 and T6 of docs/assumptions_propositions_proofs.md: expected losses, the
variance term and the errors not covered by the MCS, at one CoP and one horizon.

How the objects of the proofs document appear here:
- `P` is the probability measure of the simulation, Omega its sample space.
- The real random variable `X` is the simulated IRF IR_k. `P[X]` is its expectation E IR_k
  and `Var[X; P]` its variance sigma^2. `MemLp X 2 P` says E IR_k^2 is finite.
- `Y` is the mean IRbar of the M reference runs, independent of `X` (`IndepFun X Y P`).
- `D` is the data IRF IR^d, or IR^{d*} = IR^d - bhat_d for loss (2.11). It is a constant,
  which is the conditioning on the data used in the proofs document, except in
  `T6_unconditional_mean`, where it is random and independent of the bias estimate.
- IR_true is not a separate variable: it is E IR_k - b, so it appears as `P[X] - b`.

Every result is an exact identity: no expansion and no limit is involved.
-/

open MeasureTheory ProbabilityTheory

namespace Bias

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Second moment about a constant: E (X - D)^2 = (E X - D)^2 + Var X. Every expected loss
in this file reduces to this identity. -/
theorem second_moment_about (X : Ω → ℝ) (hX : MemLp X 2 P) (D : ℝ) :
    ∫ ω, (X ω - D) ^ 2 ∂P = (P[X] - D) ^ 2 + Var[X; P] := by
  have hXi : Integrable X P := hX.integrable one_le_two
  have hX2 : Integrable (fun ω => X ω ^ 2) P := hX.integrable_sq
  -- Var X = E X^2 - (E X)^2, then expand (X - D)^2 and integrate term by term.
  rw [variance_eq_sub hX]
  have hexp : (fun ω => (X ω - D) ^ 2) = fun ω => X ω ^ 2 - 2 * D * X ω + D ^ 2 := by
    ext ω; ring
  have hlin : Integrable (fun ω => 2 * D * X ω) P := hXi.const_mul _
  have hfirst : Integrable (fun ω => X ω ^ 2 - 2 * D * X ω) P := hX2.sub hlin
  rw [hexp, integral_add hfirst (integrable_const _), integral_sub hX2 hlin,
    integral_const_mul, integral_const]
  simp only [Pi.pow_apply, probReal_univ, smul_eq_mul, one_mul]
  ring

/-- T1, eq. (2.1). IR_k = IR_true + b + e with E e = 0 and Var e = sigma^2. -/
theorem T1_expected_naive_loss (e : Ω → ℝ) (he : MemLp e 2 P) (he0 : P[e] = 0)
    (IR_true b IR_d : ℝ) :
    ∫ ω, (IR_true + b + e ω - IR_d) ^ 2 ∂P
      = (IR_true - IR_d) ^ 2 + Var[e; P] + b ^ 2 + 2 * b * (IR_true - IR_d) := by
  have h := second_moment_about e he (IR_d - IR_true - b)
  have hrw : (fun ω => (IR_true + b + e ω - IR_d) ^ 2)
      = fun ω => (e ω - (IR_d - IR_true - b)) ^ 2 := by ext ω; ring
  rw [hrw, h, he0]
  ring

/-- T1, eq. (2.2): the last three terms of (2.1) rewritten with E IR_k = IR_true + b. -/
theorem T1_nuisance_rewrite (sigma2 b IR_true IR_d : ℝ) :
    sigma2 + b ^ 2 + 2 * b * (IR_true - IR_d)
      = sigma2 - b ^ 2 + 2 * b * ((IR_true + b) - IR_d) := by
  ring

/-- T3, eq. (2.3), with the variance term at its expectation sigma^2 = Var IR_k and
the bias estimates equal to the true biases. IR_true is E IR_k - b by definition. -/
theorem T3_corrected_loss_unbiased (X : Ω → ℝ) (hX : MemLp X 2 P) (D b : ℝ) :
    ∫ ω, ((X ω - D) ^ 2 - Var[X; P] + b ^ 2 - 2 * b * (X ω - D)) ∂P
      = (P[X] - b - D) ^ 2 := by
  have hXi : Integrable X P := hX.integrable one_le_two
  have hsq : Integrable (fun ω => (X ω - D) ^ 2) P :=
    (hX.sub (memLp_const D)).integrable_sq
  have hlin : Integrable (fun ω => 2 * b * (X ω - D)) P :=
    (hXi.sub (integrable_const D)).const_mul _
  have h1 : Integrable (fun ω => (X ω - D) ^ 2 - Var[X; P]) P := hsq.sub (integrable_const _)
  have h2 : Integrable (fun ω => (X ω - D) ^ 2 - Var[X; P] + b ^ 2) P :=
    h1.add (integrable_const _)
  rw [integral_sub h2 hlin, integral_add h1 (integrable_const _),
    integral_sub hsq (integrable_const _), second_moment_about X hX D,
    integral_const_mul, integral_sub hXi (integrable_const D)]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  ring

/-- T3, last sentence: without the bias terms the expectation is the target (2.5). -/
theorem T3_without_bias_terms (X : Ω → ℝ) (hX : MemLp X 2 P) (D : ℝ) :
    ∫ ω, ((X ω - D) ^ 2 - Var[X; P]) ∂P = (P[X] - D) ^ 2 := by
  have hsq : Integrable (fun ω => (X ω - D) ^ 2) P :=
    (hX.sub (memLp_const D)).integrable_sq
  rw [integral_sub hsq (integrable_const _), second_moment_about X hX D]
  simp

/-- T5, eq. (2.4). X = IR_k and Y = IRbar are independent with the same mean. -/
theorem T5_expected_square_difference (X Y : Ω → ℝ) (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    (hXY : IndepFun X Y P) (hmean : P[Y] = P[X]) :
    ∫ ω, (X ω - Y ω) ^ 2 ∂P = Var[X; P] + Var[Y; P] := by
  -- X - Y has mean zero, so its second moment is Var(X - Y), and independence turns that
  -- into Var X + Var(-Y) = Var X + Var Y.
  have hD : MemLp (fun ω => X ω - Y ω) 2 P := hX.sub hY
  have h := second_moment_about (fun ω => X ω - Y ω) hD 0
  simp only [sub_zero] at h
  rw [h, integral_sub (hX.integrable one_le_two) (hY.integrable one_le_two), hmean, sub_self]
  have hneg : MemLp (fun ω => -Y ω) 2 P := hY.neg
  have hind : IndepFun X (fun ω => -Y ω) P := hXY.comp measurable_id measurable_neg
  have hv := hind.variance_add hX hneg
  have hsub : (X + fun ω => -Y ω) = fun ω => X ω - Y ω := by ext ω; simp [sub_eq_add_neg]
  rw [hsub] at hv
  rw [hv, variance_fun_neg]
  ring

/-- T5, eq. (2.4) with Var IRbar = sigma^2 / M, and the unbiasedness of c (IR_k - IRbar)^2. -/
theorem T5_scaled_square_unbiased (X Y : Ω → ℝ) (hX : MemLp X 2 P) (hY : MemLp Y 2 P)
    (hXY : IndepFun X Y P) (hmean : P[Y] = P[X]) (M : ℝ) (hM : 0 < M)
    (hvar : Var[Y; P] = Var[X; P] / M) :
    ∫ ω, (X ω - Y ω) ^ 2 ∂P = (M + 1) / M * Var[X; P] ∧
    ∫ ω, M / (M + 1) * (X ω - Y ω) ^ 2 ∂P = Var[X; P] := by
  have h := T5_expected_square_difference X Y hX hY hXY hmean
  rw [hvar] at h
  have hM1 : M + 1 ≠ 0 := by linarith
  refine ⟨by rw [h]; field_simp, ?_⟩
  rw [integral_const_mul, h]
  field_simp

/-- T5, eq. (2.5): the conditional mean of c (IR_k - ybar)^2 given IRbar = ybar, and its
gap from sigma^2. -/
theorem T5_conditional_gap (X : Ω → ℝ) (hX : MemLp X 2 P) (ybar M : ℝ) (hM : 0 < M) :
    ∫ ω, M / (M + 1) * (X ω - ybar) ^ 2 ∂P
      = M / (M + 1) * (Var[X; P] + (P[X] - ybar) ^ 2) ∧
    Var[X; P] - M / (M + 1) * (Var[X; P] + (P[X] - ybar) ^ 2)
      = Var[X; P] / (M + 1) - M / (M + 1) * (P[X] - ybar) ^ 2 := by
  have hM1 : M + 1 ≠ 0 := by linarith
  refine ⟨by rw [integral_const_mul, second_moment_about X hX ybar]; ring, ?_⟩
  field_simp
  ring

/-- T5: the gap (2.5) has mean zero over the reference runs, using only independence and
finite variance (through E (mu - IRbar)^2 = Var IRbar = sigma^2 / M). -/
theorem T5_gap_mean_zero (Y : Ω → ℝ) (hY : MemLp Y 2 P) (mu sigma2 M : ℝ) (hM : 0 < M)
    (hmean : P[Y] = mu) (hvar : Var[Y; P] = sigma2 / M) :
    ∫ ω, (sigma2 / (M + 1) - M / (M + 1) * (mu - Y ω) ^ 2) ∂P = 0 := by
  have hM1 : M + 1 ≠ 0 := by linarith
  have hsq : Integrable (fun ω => (mu - Y ω) ^ 2) P :=
    ((memLp_const mu).sub hY).integrable_sq
  have hrw : (fun ω => (mu - Y ω) ^ 2) = fun ω => (Y ω - mu) ^ 2 := by ext ω; ring
  rw [integral_sub (integrable_const _) (hsq.const_mul _), integral_const_mul, hrw,
    second_moment_about Y hY mu, hmean, hvar]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self]
  field_simp
  ring

/-- T6, eq. (2.6): conditional mean of loss (2.11) minus target (2.9), from the bias terms at
one horizon. The bias estimate bhat and D = IR^{d*} are fixed (conditioning on the reference
runs and the data); the variance term is at sigma^2. -/
theorem T6_bias_term_gap (X : Ω → ℝ) (hX : MemLp X 2 P) (D b bhat : ℝ) :
    ∫ ω, ((X ω - D) ^ 2 - Var[X; P] + bhat ^ 2 - 2 * bhat * (X ω - D)) ∂P
        - (P[X] - b - D) ^ 2
      = bhat ^ 2 - b ^ 2 - 2 * (bhat - b) * (P[X] - D) := by
  rw [T3_corrected_loss_unbiased X hX D bhat]
  ring

/-- T6: if E bhat = b and bhat is independent of D = IR^{d*} (reference runs independent of
the data), the unconditional mean of (2.6) is Var bhat. -/
theorem T6_unconditional_mean (Bhat D : Ω → ℝ) (hB : MemLp Bhat 2 P) (hD : Integrable D P)
    (hBD : IndepFun Bhat D P) (mu b : ℝ) (hmean : P[Bhat] = b) :
    ∫ ω, (Bhat ω ^ 2 - b ^ 2 - 2 * (Bhat ω - b) * (mu - D ω)) ∂P = Var[Bhat; P] := by
  -- The cross term factorises by independence into E(bhat - b) E(mu - D) = 0, and what is
  -- left, E bhat^2 - b^2, is Var bhat because E bhat = b.
  have hBi : Integrable Bhat P := hB.integrable one_le_two
  have hB2 : Integrable (fun ω => Bhat ω ^ 2) P := hB.integrable_sq
  have hind : IndepFun (fun ω => Bhat ω - b) (fun ω => mu - D ω) P :=
    hBD.comp (measurable_id.sub_const b) (measurable_const.sub measurable_id)
  have hprod : Integrable (fun ω => (Bhat ω - b) * (mu - D ω)) P :=
    hind.integrable_mul (hBi.sub (integrable_const b)) ((integrable_const mu).sub hD)
  have hcross : ∫ ω, (Bhat ω - b) * (mu - D ω) ∂P = 0 := by
    rw [hind.integral_fun_mul_eq_mul_integral
      ((hBi.sub (integrable_const b)).aestronglyMeasurable)
      (((integrable_const mu).sub hD).aestronglyMeasurable),
      integral_sub hBi (integrable_const b), hmean]
    simp
  have hrw : (fun ω => Bhat ω ^ 2 - b ^ 2 - 2 * (Bhat ω - b) * (mu - D ω))
      = fun ω => (Bhat ω ^ 2 - b ^ 2) - 2 * ((Bhat ω - b) * (mu - D ω)) := by
    ext ω; ring
  have h1 : Integrable (fun ω => Bhat ω ^ 2 - b ^ 2) P := hB2.sub (integrable_const _)
  have h2 : Integrable (fun ω => 2 * ((Bhat ω - b) * (mu - D ω))) P := hprod.const_mul _
  rw [hrw, integral_sub h1 h2,
    integral_sub hB2 (integrable_const _), integral_const_mul, hcross, variance_eq_sub hB, hmean]
  simp

/-- T6, eq. (2.7): replacing D by D - e_d changes the loss differential between CoPs i and k,
(IR_i - D)^2 - (IR_k - D)^2, by exactly +2 e_d (IR_i - IR_k). -/
theorem T6_differential_shift (IR_i IR_k D e_d : ℝ) :
    ((IR_i - (D - e_d)) ^ 2 - (IR_k - (D - e_d)) ^ 2) - ((IR_i - D) ^ 2 - (IR_k - D) ^ 2)
      = 2 * e_d * (IR_i - IR_k) := by
  ring

/-- The opposite sign, -2 e_d (IR_i - IR_k), is not the change: it differs from the true
change whenever e_d and IR_i - IR_k are both nonzero. -/
theorem T6_minus_sign_is_wrong (IR_i IR_k D e_d : ℝ) (he : e_d ≠ 0) (hik : IR_i ≠ IR_k) :
    ((IR_i - (D - e_d)) ^ 2 - (IR_k - (D - e_d)) ^ 2) - ((IR_i - D) ^ 2 - (IR_k - D) ^ 2)
      ≠ -2 * e_d * (IR_i - IR_k) := by
  rw [T6_differential_shift]
  intro h
  have : 4 * e_d * (IR_i - IR_k) = 0 := by linarith
  have hd : IR_i - IR_k ≠ 0 := sub_ne_zero.mpr hik
  simp_all

end Bias
