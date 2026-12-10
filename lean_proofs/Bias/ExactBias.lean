import Bias.BiasFormula
import Bias.ExactCovariance

/-!
B1(b), B1(c), the exact least squares remainder and B4 in
docs/assumptions_propositions_proofs.md: the bias of the IRF in terms of exact moments.

How the objects appear here:
- B1(b) is an exact identity between expectations of expansion terms; `a` is grad g(beta_0)'
  and `B` the Hessian as a bilinear form, as in `Bias/Expansion.lean`. The double sum
  sum_{c,d} B(e_c, e_d) Sigma_cd is tr(hess g Sigma).
- B1(c) relates the exact bias b_T = E g(betahat) - g(beta_0) to the expansion bias through
  the remainder rho_T of (3.1a). `B1_exact_bias_of_P3` derives the integrability of the
  expansion terms from (P3a) and (P3b) instead of assuming it.
- The exact least squares remainder is the one in Part 4 of the proofs document, under P3c;
  `HTinv` and `Hinv` are inverses of H_T and H.
- B4 is (3.8) with the exact covariance C_T, written with the matrix A = H^{-1} and the vector
  grad g as in `Bias/BiasFormula.lean`, so that the identity B4 (`B4_mean_delta2`) can be
  plugged in.
-/

open MeasureTheory Filter Topology Matrix

namespace Bias

variable {p : ℕ}

local notation "E" => Fin p → ℝ

/-- A bilinear form in coordinates: B(x, y) = sum_{c,d} x_c y_d B(e_c, e_d). -/
theorem bilinear_coord (B : E →L[ℝ] E →L[ℝ] ℝ) (x y : E) :
    B x y = ∑ c, ∑ d, x c * y d * B (Pi.single c 1) (Pi.single d 1) := by
  have hbasis : ∀ z : E, z = ∑ c, z c • (Pi.single c 1 : E) := fun z => by
    ext i; simp [Pi.single_apply]
  conv_lhs => rw [hbasis x, hbasis y]
  simp only [map_sum, map_smul, ContinuousLinearMap.coe_sum', Finset.sum_apply,
    ContinuousLinearMap.coe_smul', Pi.smul_apply, smul_eq_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  ring

/-- x y z <= (x^3 + y^3 + z^3) / 3 for x, y, z >= 0. -/
theorem amgm_three (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    x * y * z ≤ (x ^ 3 + y ^ 3 + z ^ 3) / 3 := by
  nlinarith [mul_nonneg (add_nonneg (add_nonneg hx hy) hz) (sq_nonneg (x - y)),
    mul_nonneg (add_nonneg (add_nonneg hx hy) hz) (sq_nonneg (y - z)),
    mul_nonneg (add_nonneg (add_nonneg hx hy) hz) (sq_nonneg (z - x))]

/-- The exact least squares remainder (Part 4 of the proofs document). With x = -H_T^{-1} s,
delta_1 = -H^{-1} s and delta_2 = -H^{-1} (H_T - H) delta_1 as in (1.2)-(1.3),
x - delta_1 - delta_2 = -H_T^{-1} (H_T - H) H^{-1} (H_T - H) H^{-1} s. Only a left inverse of H_T
and a right inverse of H are used. -/
theorem B1_ols_remainder (HT H HTinv Hinv : E →L[ℝ] E) (hHT : ∀ v, HTinv (HT v) = v)
    (hH : ∀ v, H (Hinv v) = v) (s : E) :
    -HTinv s - (-Hinv s) - (-Hinv ((HT - H) (-Hinv s)))
      = -HTinv ((HT - H) (Hinv ((HT - H) (Hinv s)))) := by
  -- With y = H^{-1} s and z = (H_T - H) y: H_T^{-1} z = y - H_T^{-1} s, and
  -- H_T^{-1} (H_T - H) H^{-1} z = H^{-1} z - H_T^{-1} z.
  set y := Hinv s
  set z := (HT - H) y
  have h1 : HTinv z = y - HTinv s := by
    simp only [z, ContinuousLinearMap.sub_apply, map_sub, hHT, y, hH]
  have h2 : HTinv ((HT - H) (Hinv z)) = Hinv z - HTinv z := by
    simp only [ContinuousLinearMap.sub_apply, map_sub, hHT, hH]
  rw [h2, h1]
  simp only [map_neg, z]
  abel

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- Sufficient condition for B1(c) for OLS with a linear g: with
rho^beta_T = -H_T^{-1} (H_T - H) H^{-1} (H_T - H) H^{-1} s_T(beta_0), the exact least squares
remainder, T^(3/2) E|a rho^beta_T| <= ||a|| ||H^{-1}||^2 (C1 + C2 + C3) / 3 when
E||H_T^{-1}||^3 <= C1, E(sqrt(T) ||H_T - H||)^6 <= C2 and E(sqrt(T) ||s_T(beta_0)||)^3 <= C3. -/
theorem B1_ols_remainder_moment (a : E →L[ℝ] ℝ) (HT HTinv : ℕ → Ω → (E →L[ℝ] E))
    (H Hinv : E →L[ℝ] E) (s : ℕ → Ω → E) {C1 C2 C3 : ℝ}
    (hmeas : ∀ T, AEStronglyMeasurable
      (fun ω => a (HTinv T ω ((HT T ω - H) (Hinv ((HT T ω - H) (Hinv (s T ω))))))) P)
    (hX3 : ∀ T, Integrable (fun ω => ‖HTinv T ω‖ ^ 3) P ∧ ∫ ω, ‖HTinv T ω‖ ^ 3 ∂P ≤ C1)
    (hY6 : ∀ T : ℕ, Integrable (fun ω => (Real.sqrt T * ‖HT T ω - H‖) ^ 6) P ∧
      ∫ ω, (Real.sqrt T * ‖HT T ω - H‖) ^ 6 ∂P ≤ C2)
    (hZ3 : ∀ T : ℕ, Integrable (fun ω => (Real.sqrt T * ‖s T ω‖) ^ 3) P ∧
      ∫ ω, (Real.sqrt T * ‖s T ω‖) ^ 3 ∂P ≤ C3) (T : ℕ) (hT : 1 ≤ T) :
    Integrable (fun ω => |a (HTinv T ω ((HT T ω - H) (Hinv ((HT T ω - H) (Hinv (s T ω))))))|) P ∧
    (T : ℝ) * Real.sqrt T *
      ∫ ω, |a (HTinv T ω ((HT T ω - H) (Hinv ((HT T ω - H) (Hinv (s T ω))))))| ∂P
      ≤ ‖a‖ * ‖Hinv‖ ^ 2 * ((C1 + C2 + C3) / 3) := by
  set X := fun ω => ‖HTinv T ω‖
  set Y := fun ω => (Real.sqrt T * ‖HT T ω - H‖) ^ 2
  set Z := fun ω => Real.sqrt T * ‖s T ω‖
  set ρ := fun ω => a (HTinv T ω ((HT T ω - H) (Hinv ((HT T ω - H) (Hinv (s T ω))))))
  have hT3 : (T : ℝ) * Real.sqrt T = Real.sqrt T ^ 3 := by
    linear_combination (-Real.sqrt T) * (Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) T))
  -- Pointwise: |rho| <= ||a|| ||H_T^{-1}|| ||H_T - H||^2 ||H^{-1}||^2 ||s||, so
  -- T^(3/2) |rho| <= ||a|| ||H^{-1}||^2 X Y Z <= ||a|| ||H^{-1}||^2 (X^3 + Y^3 + Z^3) / 3.
  have hpt : ∀ ω, |ρ ω| ≤ ‖a‖ * ‖HTinv T ω‖ * ‖HT T ω - H‖ * ‖Hinv‖ * ‖HT T ω - H‖ * ‖Hinv‖
      * ‖s T ω‖ := fun ω => by
    rw [← Real.norm_eq_abs]
    refine (a.le_opNorm _).trans ?_
    have n1 := (HTinv T ω).le_opNorm ((HT T ω - H) (Hinv ((HT T ω - H) (Hinv (s T ω)))))
    have n2 := (HT T ω - H).le_opNorm (Hinv ((HT T ω - H) (Hinv (s T ω))))
    have n3 := Hinv.le_opNorm ((HT T ω - H) (Hinv (s T ω)))
    have n4 := (HT T ω - H).le_opNorm (Hinv (s T ω))
    have n5 := Hinv.le_opNorm (s T ω)
    calc ‖a‖ * ‖HTinv T ω ((HT T ω - H) (Hinv ((HT T ω - H) (Hinv (s T ω)))))‖
        ≤ ‖a‖ * (‖HTinv T ω‖ * (‖HT T ω - H‖ * (‖Hinv‖ * (‖HT T ω - H‖ * (‖Hinv‖
          * ‖s T ω‖))))) := by gcongr; exact n1.trans (by gcongr; exact n2.trans (by
            gcongr; exact n3.trans (by gcongr; exact n4.trans (by gcongr))))
      _ = _ := by ring
  have hbound : ∀ ω, (T : ℝ) * Real.sqrt T * |ρ ω|
      ≤ ‖a‖ * ‖Hinv‖ ^ 2 * ((X ω ^ 3 + Y ω ^ 3 + Z ω ^ 3) / 3) := fun ω => by
    have hY0 : 0 ≤ Y ω := by positivity
    have hk : 0 ≤ ‖a‖ * ‖Hinv‖ ^ 2 := by positivity
    calc (T : ℝ) * Real.sqrt T * |ρ ω|
        ≤ Real.sqrt T ^ 3 * (‖a‖ * ‖HTinv T ω‖ * ‖HT T ω - H‖ * ‖Hinv‖ * ‖HT T ω - H‖
          * ‖Hinv‖ * ‖s T ω‖) := by rw [hT3]; gcongr; exact hpt ω
      _ = ‖a‖ * ‖Hinv‖ ^ 2 * (X ω * Y ω * Z ω) := by simp only [X, Y, Z]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (amgm_three _ _ _ (norm_nonneg _) hY0 (by positivity)) hk
  have hY3 : Integrable (fun ω => Y ω ^ 3) P := by
    simp only [Y]; simp_rw [← pow_mul]; exact (hY6 T).1
  have hsum : Integrable (fun ω => ‖a‖ * ‖Hinv‖ ^ 2 * ((X ω ^ 3 + Y ω ^ 3 + Z ω ^ 3) / 3)) P :=
    ((((hX3 T).1.add hY3).add (hZ3 T).1).div_const 3).const_mul _
  have hρint : Integrable (fun ω => |ρ ω|) P := by
    have h1 : 1 ≤ Real.sqrt T := by rw [Real.one_le_sqrt]; exact_mod_cast hT
    refine Integrable.mono' hsum (hmeas T).norm (Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_abs]
    have := hbound ω
    have hT1 : (1 : ℝ) ≤ (T : ℝ) * Real.sqrt T := by rw [hT3]; exact one_le_pow₀ h1
    nlinarith [abs_nonneg (ρ ω)]
  refine ⟨hρint, ?_⟩
  rw [← integral_const_mul]
  calc ∫ ω, (T : ℝ) * Real.sqrt T * |ρ ω| ∂P
      ≤ ∫ ω, ‖a‖ * ‖Hinv‖ ^ 2 * ((X ω ^ 3 + Y ω ^ 3 + Z ω ^ 3) / 3) ∂P :=
        integral_mono (hρint.const_mul _) hsum hbound
    _ = ‖a‖ * ‖Hinv‖ ^ 2 * ((∫ ω, X ω ^ 3 ∂P + ∫ ω, Y ω ^ 3 ∂P + ∫ ω, Z ω ^ 3 ∂P) / 3) := by
        have i1 : Integrable (fun ω => X ω ^ 3) P := (hX3 T).1
        have i3 : Integrable (fun ω => Z ω ^ 3) P := (hZ3 T).1
        have i12 : Integrable (fun ω => X ω ^ 3 + Y ω ^ 3) P := i1.add hY3
        rw [integral_const_mul, integral_div, integral_add i12 i3, integral_add i1 hY3]
    _ ≤ _ := by
        have hY3C : ∫ ω, Y ω ^ 3 ∂P ≤ C2 := by
          simp only [Y]; simp_rw [← pow_mul]; exact (hY6 T).2
        have hk : 0 ≤ ‖a‖ * ‖Hinv‖ ^ 2 := by positivity
        gcongr
        · exact (hX3 T).2
        · exact (hZ3 T).2

/-- B1(b), eq. (3.0): with E delta_1 = 0, the expansion bias is
E[a(delta_1 + delta_2) + (1/2) B(delta_1, delta_1)] = a(E delta_2) + (1/2) sum_{c,d} B(e_c, e_d) Sigma_cd,
Sigma_cd = E[delta_1c delta_1d]; the double sum is tr(hess g Sigma). -/
theorem B1_expansion_bias (a : E →L[ℝ] ℝ) (B : E →L[ℝ] E →L[ℝ] ℝ) (δ1 δ2 : Ω → E)
    (hδ1 : Integrable δ1 P) (hδ2 : Integrable δ2 P) (hmean : ∫ ω, δ1 ω ∂P = 0)
    (hsq : ∀ c d, Integrable (fun ω => δ1 ω c * δ1 ω d) P) :
    ∫ ω, (a (δ1 ω + δ2 ω) + (1 / 2) * B (δ1 ω) (δ1 ω)) ∂P
      = a (∫ ω, δ2 ω ∂P)
        + (1 / 2) * ∑ c, ∑ d, B (Pi.single c 1) (Pi.single d 1) * ∫ ω, δ1 ω c * δ1 ω d ∂P := by
  -- Write B(delta_1, delta_1) in coordinates; every term is integrable by hsq.
  have hcoord : (fun ω => B (δ1 ω) (δ1 ω))
      = fun ω => ∑ c, ∑ d, δ1 ω c * δ1 ω d * B (Pi.single c 1) (Pi.single d 1) := by
    ext ω; exact bilinear_coord B (δ1 ω) (δ1 ω)
  have hterm : ∀ c d, Integrable
      (fun ω => δ1 ω c * δ1 ω d * B (Pi.single c 1) (Pi.single d 1)) P :=
    fun c d => (hsq c d).mul_const _
  have hBint : Integrable (fun ω => B (δ1 ω) (δ1 ω)) P := by
    rw [hcoord]
    exact integrable_finsetSum _ fun c _ => integrable_finsetSum _ fun d _ => hterm c d
  have haint : Integrable (fun ω => a (δ1 ω + δ2 ω)) P := a.integrable_comp (hδ1.add hδ2)
  have hcomm : ∫ ω, a (δ1 ω + δ2 ω) ∂P = a (∫ ω, (δ1 ω + δ2 ω) ∂P) :=
    ContinuousLinearMap.integral_comp_comm a (hδ1.add hδ2)
  rw [integral_add haint (hBint.const_mul _), integral_const_mul, hcomm, integral_add hδ1 hδ2,
    hmean, zero_add, hcoord,
    integral_finsetSum _ fun c _ => integrable_finsetSum _ fun d _ => hterm c d]
  congr 2
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [integral_finsetSum _ fun d _ => hterm c d]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [integral_mul_const, mul_comm]

omit [IsProbabilityMeasure P] in
/-- B1(c), eq. (3.1), under the condition of B1(c): if
T E rho_T -> 0, where rho_T = G_T - X_T is the difference between g(betahat) - g(beta_0) and
its second-order expansion, then T (b_T - b-tilde_T) -> 0, with b_T = E G_T the exact bias and
b-tilde_T = E X_T the expansion bias. The condition is also necessary, because
b_T - b-tilde_T = E rho_T. -/
theorem B1_exact_bias_of_mean_remainder (G X : ℕ → Ω → ℝ) (hG : ∀ T, Integrable (G T) P)
    (hX : ∀ T, Integrable (X T) P)
    (hρ : Tendsto (fun T : ℕ => (T : ℝ) * ∫ ω, (G T ω - X T ω) ∂P) atTop (𝓝 0)) :
    Tendsto (fun T : ℕ => (T : ℝ) * (∫ ω, G T ω ∂P - ∫ ω, X T ω ∂P)) atTop (𝓝 0) :=
  hρ.congr fun T => by rw [integral_sub (hG T) (hX T)]

omit [IsProbabilityMeasure P] in
/-- Sufficient condition for B1(c): T E|rho_T| -> 0 implies T E rho_T -> 0, since
|E rho_T| <= E|rho_T|. -/
theorem tendsto_scaled_mean_of_abs (ρ : ℕ → Ω → ℝ)
    (h : Tendsto (fun T : ℕ => (T : ℝ) * ∫ ω, |ρ T ω| ∂P) atTop (𝓝 0)) :
    Tendsto (fun T : ℕ => (T : ℝ) * ∫ ω, ρ T ω ∂P) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun T => ?_) h
  rw [norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg T)]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (Nat.cast_nonneg T)

omit [IsProbabilityMeasure P] in
/-- B1(c), eq. (3.1), under the sufficient condition T E|rho_T| -> 0. -/
theorem B1_exact_bias (G X : ℕ → Ω → ℝ) (hG : ∀ T, Integrable (G T) P)
    (hX : ∀ T, Integrable (X T) P)
    (hρ : Tendsto (fun T : ℕ => (T : ℝ) * ∫ ω, |G T ω - X T ω| ∂P) atTop (𝓝 0)) :
    Tendsto (fun T : ℕ => (T : ℝ) * (∫ ω, G T ω ∂P - ∫ ω, X T ω ∂P)) atTop (𝓝 0) :=
  B1_exact_bias_of_mean_remainder G X hG hX
    (tendsto_scaled_mean_of_abs (fun T ω => G T ω - X T ω) hρ)

/-- B1(c) with the integrability of the expansion terms derived from (P3a) and (P3b), as
B1(b) and B1(c) of the proofs document state it. The expansion is
X_T = a(delta_1 + delta_2) + (1/2) B(delta_1, delta_1), with delta_2 from (1.3):
delta_2 = -H^{-1}((H_T(beta_0) - H) delta_1) - (1/2) H^{-1} R(delta_1, delta_1). If
T ||delta_1||^2 is uniformly integrable (P3a) and the coordinates of T (H_T(beta_0) - H) delta_1
are uniformly integrable (P3b), then X_T is integrable for every T >= 1, so with g(betahat)
integrable and T E rho_T -> 0, T (b_T - b-tilde_T) -> 0. Here `A0 T omega` is
H_T(beta_0) - H and `Hinv` is H^{-1}. -/
theorem B1_exact_bias_of_P3 (G : ℕ → Ω → ℝ) (a : E →L[ℝ] ℝ) (B : E →L[ℝ] E →L[ℝ] ℝ)
    (Hinv : E →L[ℝ] E) (R : E →L[ℝ] E →L[ℝ] E) (A0 : ℕ → Ω → (E →L[ℝ] E))
    (δ1 δ2 : ℕ → Ω → E)
    (hδ2 : ∀ T ω, δ2 T ω
      = -Hinv (A0 T ω (δ1 T ω)) - (1 / 2 : ℝ) • Hinv (R (δ1 T ω) (δ1 T ω)))
    (hG : ∀ T, Integrable (G T) P)
    (hδ1 : ∀ T, Measurable (δ1 T))
    (hP3a : UniformlyIntegrable P fun (T : ℕ) ω => (Real.sqrt T * ‖δ1 T ω‖) ^ 2)
    (hP3b : ∀ i, UniformlyIntegrable P fun (T : ℕ) ω => (T : ℝ) * A0 T ω (δ1 T ω) i)
    (hρ : Tendsto (fun T : ℕ => (T : ℝ) * ∫ ω, (G T ω
      - (a (δ1 T ω + δ2 T ω) + (1 / 2) * B (δ1 T ω) (δ1 T ω))) ∂P) atTop (𝓝 0)) :
    Tendsto (fun T : ℕ => (T : ℝ) * (∫ ω, G T ω ∂P
      - ∫ ω, (a (δ1 T ω + δ2 T ω) + (1 / 2) * B (δ1 T ω) (δ1 T ω)) ∂P)) atTop (𝓝 0) := by
  have hX : ∀ T : ℕ, 1 ≤ T → Integrable
      (fun ω => a (δ1 T ω + δ2 T ω) + (1 / 2) * B (δ1 T ω) (δ1 T ω)) P := by
    intro T hT
    have hT0 : (T : ℝ) ≠ 0 := by positivity
    -- ||delta_1||^2 = T^-1 (sqrt(T) ||delta_1||)^2 is integrable.
    have hsq : Integrable (fun ω => ‖δ1 T ω‖ ^ 2) P := by
      refine ((hP3a.1 T).const_mul (T : ℝ)⁻¹).congr (Eventually.of_forall fun ω => ?_)
      simp only
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg T)]
      field_simp
    have hδ1i : Integrable (δ1 T) P :=
      ((integrable_const 1).add hsq).mono' (hδ1 T).aestronglyMeasurable
        (Eventually.of_forall fun ω => by
          simp only [Pi.add_apply]; nlinarith [sq_nonneg (‖δ1 T ω‖ - 1)])
    -- (H_T(beta_0) - H) delta_1 has integrable coordinates T^-1 times those in (P3b).
    have hA0i : Integrable (fun ω => A0 T ω (δ1 T ω)) P :=
      integrable_pi_iff.mpr fun j => (((hP3b j).1 T).const_mul (T : ℝ)⁻¹).congr
        (Eventually.of_forall fun ω => by simp only; field_simp)
    -- R(delta_1, delta_1) and B(delta_1, delta_1) are bounded by constants times ||delta_1||^2.
    have hRi : Integrable (fun ω => R (δ1 T ω) (δ1 T ω)) P :=
      (hsq.const_mul ‖R‖).mono'
        (R.continuous₂.measurable.comp ((hδ1 T).prodMk (hδ1 T))).aestronglyMeasurable
        (Eventually.of_forall fun ω => (R.le_opNorm₂ _ _).trans (le_of_eq (by ring)))
    have hBi : Integrable (fun ω => B (δ1 T ω) (δ1 T ω)) P :=
      (hsq.const_mul ‖B‖).mono'
        (B.continuous₂.measurable.comp ((hδ1 T).prodMk (hδ1 T))).aestronglyMeasurable
        (Eventually.of_forall fun ω => (B.le_opNorm₂ _ _).trans (le_of_eq (by ring)))
    have hδ2i : Integrable (δ2 T) P := by
      rw [show δ2 T = fun ω => -Hinv (A0 T ω (δ1 T ω))
          - (1 / 2 : ℝ) • Hinv (R (δ1 T ω) (δ1 T ω)) from funext (hδ2 T)]
      exact (Hinv.integrable_comp hA0i).neg.sub ((Hinv.integrable_comp hRi).smul (1 / 2 : ℝ))
    exact (a.integrable_comp (hδ1i.add hδ2i)).add (hBi.const_mul _)
  refine hρ.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with T hT
  rw [integral_sub (hG T) (hX T hT)]

/-- B1(c), rate: sup_T T^(3/2) E|rho_T| <= K gives T E|rho_T| -> 0, so B1_exact_bias applies,
and then |b_T - b-tilde_T| <= K T^(-3/2). -/
theorem B1_remainder_rate (G X : ℕ → Ω → ℝ) {K : ℝ}
    (hK : ∀ T : ℕ, (T : ℝ) * Real.sqrt T * ∫ ω, |G T ω - X T ω| ∂P ≤ K) :
    Tendsto (fun T : ℕ => (T : ℝ) * ∫ ω, |G T ω - X T ω| ∂P) atTop (𝓝 0) := by
  -- T E|rho| = (T^(3/2) E|rho|) / sqrt(T) <= K / sqrt(T) for T >= 1.
  have hlim : Tendsto (fun T : ℕ => K / Real.sqrt T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_sqrt_nat
  refine squeeze_zero' (Eventually.of_forall fun T => by positivity) ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with T hT
  have hs : 0 < Real.sqrt T := Real.sqrt_pos.mpr (by exact_mod_cast hT)
  rw [le_div_iff₀ hs]
  calc (T : ℝ) * (∫ ω, |G T ω - X T ω| ∂P) * Real.sqrt T
      = (T : ℝ) * Real.sqrt T * ∫ ω, |G T ω - X T ω| ∂P := by ring
    _ ≤ K := hK T

/-- B4, eq. (3.8): the bias formula (3.8) with the exact covariance C_T. Inputs: B1(c)
(T (b_T - b-tilde_T) -> 0), B1(b) (b-tilde_T = grad g . E delta_2 + q_T / 2 with
q_T = tr(hess g Sigma_T)), the identity B4 with C-tilde_T in place of C
(E delta_2 = -A C-tilde_T + A v_T / 2, `B4_mean_delta2`, since C-tilde_T - v_T = E[V delta_1] by
the definition of C-tilde in B3), and B3(b) (T (C_T - C-tilde_T) -> 0). -/
theorem B4_exact_bias_formula (grad_g : E) (A : Matrix (Fin p) (Fin p) ℝ) (b btil q : ℕ → ℝ)
    (Ed2 C Ctil v : ℕ → E)
    (hB1c : Tendsto (fun T : ℕ => (T : ℝ) * (b T - btil T)) atTop (𝓝 0))
    (hB1b : ∀ T, btil T = grad_g ⬝ᵥ Ed2 T + (1 / 2) * q T)
    (hB4 : ∀ T, Ed2 T = -(A *ᵥ Ctil T) + (1 / 2 : ℝ) • (A *ᵥ v T))
    (hB3b : ∀ i, Tendsto (fun T : ℕ => (T : ℝ) * (C T i - Ctil T i)) atTop (𝓝 0)) :
    Tendsto (fun T : ℕ => (T : ℝ) * (b T - (grad_g ⬝ᵥ (A *ᵥ ((1 / 2 : ℝ) • v T - C T))
      + (1 / 2) * q T))) atTop (𝓝 0) := by
  -- b - formula = (b - b-tilde) + grad g . A (C - C-tilde), and the second term, times T, is a
  -- fixed linear map applied to T (C - C-tilde), which tends to zero.
  have hvec : Tendsto (fun T : ℕ => (T : ℝ) • (C T - Ctil T)) atTop (𝓝 0) :=
    tendsto_pi_nhds.2 fun i => by simpa using hB3b i
  have hcont : Continuous fun w : E => grad_g ⬝ᵥ (A *ᵥ w) := by
    simp only [dotProduct, mulVec]
    fun_prop
  have hlin := (hcont.tendsto 0).comp hvec
  simp only [mulVec_zero, dotProduct_zero, Function.comp_def] at hlin
  have hsum := hB1c.add hlin
  rw [add_zero] at hsum
  refine hsum.congr fun T => ?_
  rw [hB1b T, hB4 T]
  simp only [mulVec_sub, mulVec_smul, dotProduct_add, dotProduct_neg, dotProduct_sub,
    dotProduct_smul, smul_eq_mul]
  ring

/-- B4: Sigma_T can be replaced by Var(betahat_T) in tr(hess g Sigma) and in v = R o Sigma,
because both are linear in Sigma and T (Var(betahat_T) - Sigma_T) -> 0 entrywise (B7). -/
theorem sigma_replacement (K : Fin p → Fin p → ℝ) (S S' : ℕ → Matrix (Fin p) (Fin p) ℝ)
    (h : ∀ c d, Tendsto (fun T : ℕ => (T : ℝ) * (S' T c d - S T c d)) atTop (𝓝 0)) :
    Tendsto (fun T : ℕ => (T : ℝ) * (∑ c, ∑ d, K c d * S' T c d - ∑ c, ∑ d, K c d * S T c d))
      atTop (𝓝 0) := by
  have hterm : ∀ c d, Tendsto (fun T : ℕ => K c d * ((T : ℝ) * (S' T c d - S T c d)))
      atTop (𝓝 0) := fun c d => by simpa using (h c d).const_mul (K c d)
  have hsum := tendsto_finsetSum Finset.univ fun c _ =>
    tendsto_finsetSum Finset.univ fun d _ => hterm c d
  simp only [Finset.sum_const_zero] at hsum
  refine hsum.congr fun T => ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  ring

end Bias
