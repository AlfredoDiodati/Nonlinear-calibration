import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Independence.Integration

/-!
Section 2, item T5 of docs/new_theory_for_validation.md: moments of the mean of the M
reference runs, eqs. (2.5a) and (2.5b), and the standard deviation of the gap (2.5).

`Z i = IR_i - mu` are the centred reference IRFs. They are mutually independent
(`iIndepFun Z P`) with E Z_i = 0, E Z_i^2 = sigma2 and E Z_i^4 = mu4 for every i, and have a
finite fourth moment (`MemLp (Z i) 4 P`). Identical distribution is not needed beyond these
three moments. With S_m = Z_0 + ... + Z_{m-1}, IRbar - mu = S_M / M.

The proof runs by induction on m: S_{m+1} = S_m + Z_m with Z_m independent of S_m, so every
mixed moment E[S_m^a Z_m^c] factorises (`product_moment`), and the odd ones vanish because
E S_m = E Z_m = 0. This gives E S_m^2 = m sigma2 and E S_m^4 = m mu4 + 3 m (m - 1) sigma2^2.
-/

open MeasureTheory ProbabilityTheory Finset

namespace Bias

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- A variable with a finite fourth moment has finite moments of every order up to four. -/
theorem integrable_pow_of_memLp_four {f : Ω → ℝ} (hf : MemLp f 4 P) (k : ℕ) (hk : k ≤ 4) :
    Integrable (fun ω => f ω ^ k) P := by
  have hk' : MemLp f k P := hf.mono_exponent (by exact_mod_cast hk)
  refine (integrable_norm_iff (hf.aestronglyMeasurable.pow k)).mp ?_
  simpa [norm_pow] using hk'.integrable_norm_pow'

variable (Z : ℕ → Ω → ℝ) (hind : iIndepFun Z P) (hmeas : ∀ i, Measurable (Z i))
  (hL4 : ∀ i, MemLp (Z i) 4 P)

include hind hmeas in
/-- The sum of the first m variables is independent of the next one. -/
theorem indepFun_sum_next (m : ℕ) :
    IndepFun (fun ω => ∑ i ∈ range m, Z i ω) (Z m) P := by
  -- The vector (Z_0, ..., Z_{m-1}) is independent of Z_m; S_m is a measurable function of
  -- that vector.
  have h := hind.indepFun_finset (range m) {m} (by simp) hmeas
  have hφ : Measurable fun v : (range m) → ℝ => ∑ i, v i :=
    Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)
  have hψ : Measurable fun v : ({m} : Finset ℕ) → ℝ => v ⟨m, by simp⟩ :=
    measurable_pi_apply _
  have h' := h.comp hφ hψ
  convert h' using 1
  · ext ω
    simp only [Function.comp_apply]
    exact (Finset.sum_coe_sort (range m) (fun i => Z i ω)).symm
  · rfl

include hL4 in
/-- S_m has a finite fourth moment. -/
theorem memLp_partial_sum (m : ℕ) : MemLp (fun ω => ∑ i ∈ range m, Z i ω) 4 P :=
  memLp_finsetSum (range m) (fun i _ => hL4 i)

include hind hmeas hL4 in
/-- E[S_m^a Z_m^c] = E[S_m^a] E[Z_m^c], with the product integrable, for a + c <= 4 moments. -/
theorem product_moment (m a c : ℕ) (ha : a ≤ 4) (hc : c ≤ 4) :
    Integrable (fun ω => (∑ i ∈ range m, Z i ω) ^ a * Z m ω ^ c) P ∧
    ∫ ω, (∑ i ∈ range m, Z i ω) ^ a * Z m ω ^ c ∂P
      = (∫ ω, (∑ i ∈ range m, Z i ω) ^ a ∂P) * ∫ ω, Z m ω ^ c ∂P := by
  have hI := (indepFun_sum_next Z hind hmeas m).comp (measurable_id.pow_const a)
    (measurable_id.pow_const c)
  have hSa := integrable_pow_of_memLp_four (memLp_partial_sum Z hL4 m) a ha
  have hZc := integrable_pow_of_memLp_four (hL4 m) c hc
  exact ⟨hI.integrable_mul hSa hZc,
    hI.integral_fun_mul_eq_mul_integral hSa.aestronglyMeasurable hZc.aestronglyMeasurable⟩

variable (sigma2 mu4 : ℝ) (h0 : ∀ i, P[Z i] = 0) (h2 : ∀ i, ∫ ω, Z i ω ^ 2 ∂P = sigma2)
  (h4 : ∀ i, ∫ ω, Z i ω ^ 4 ∂P = mu4)

include h0 hL4 in
/-- E S_m = 0. -/
theorem partial_sum_mean (m : ℕ) : ∫ ω, ∑ i ∈ range m, Z i ω ∂P = 0 := by
  rw [integral_finsetSum _ (fun i _ => (hL4 i).integrable (by norm_num))]
  simp [h0]

include hind hmeas hL4 h0 h2 in
/-- E S_m^2 = m sigma2, hence Var IRbar = sigma2 / M. -/
theorem partial_sum_second_moment (m : ℕ) :
    ∫ ω, (∑ i ∈ range m, Z i ω) ^ 2 ∂P = m * sigma2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    -- (S + Z)^2 = S^2 + 2 S Z + Z^2 and E[S Z] = E S E Z = 0.
    obtain ⟨hi11, he11⟩ := product_moment Z hind hmeas hL4 m 1 1 (by norm_num) (by norm_num)
    have hS2 := integrable_pow_of_memLp_four (memLp_partial_sum Z hL4 m) 2 (by norm_num)
    have hZ2 := integrable_pow_of_memLp_four (hL4 m) 2 (by norm_num)
    have hexp : (fun ω => (∑ i ∈ range (m + 1), Z i ω) ^ 2) = fun ω =>
        ((∑ i ∈ range m, Z i ω) ^ 2 + 2 * ((∑ i ∈ range m, Z i ω) ^ 1 * Z m ω ^ 1))
          + Z m ω ^ 2 := by
      ext ω; rw [sum_range_succ]; ring
    have hA : Integrable (fun ω => (∑ i ∈ range m, Z i ω) ^ 2
        + 2 * ((∑ i ∈ range m, Z i ω) ^ 1 * Z m ω ^ 1)) P := hS2.add (hi11.const_mul 2)
    rw [hexp, integral_add hA hZ2, integral_add hS2 (hi11.const_mul 2), integral_const_mul,
      he11, ih, h2]
    simp only [pow_one, partial_sum_mean Z hL4 h0 m, h0, mul_zero]
    push_cast
    ring

include hind hmeas hL4 h0 h2 h4 in
/-- E S_m^4 = m mu4 + 3 m (m - 1) sigma2^2. -/
theorem partial_sum_fourth_moment (m : ℕ) :
    ∫ ω, (∑ i ∈ range m, Z i ω) ^ 4 ∂P = m * mu4 + 3 * m * (m - 1) * sigma2 ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    -- (S + Z)^4 = S^4 + 4 S^3 Z + 6 S^2 Z^2 + 4 S Z^3 + Z^4. The two terms with an odd
    -- power of Z or of S have mean zero, and E[S^2 Z^2] = m sigma2 * sigma2, so
    -- E S_{m+1}^4 = E S_m^4 + 6 m sigma2^2 + mu4.
    obtain ⟨i31, e31⟩ := product_moment Z hind hmeas hL4 m 3 1 (by norm_num) (by norm_num)
    obtain ⟨i22, e22⟩ := product_moment Z hind hmeas hL4 m 2 2 (by norm_num) (by norm_num)
    obtain ⟨i13, e13⟩ := product_moment Z hind hmeas hL4 m 1 3 (by norm_num) (by norm_num)
    have hS4 := integrable_pow_of_memLp_four (memLp_partial_sum Z hL4 m) 4 (by norm_num)
    have hZ4 := integrable_pow_of_memLp_four (hL4 m) 4 (by norm_num)
    set S := fun ω => ∑ i ∈ range m, Z i ω with hSdef
    have hexp : (fun ω => (∑ i ∈ range (m + 1), Z i ω) ^ 4) = fun ω =>
        (((S ω ^ 4 + 4 * (S ω ^ 3 * Z m ω ^ 1)) + 6 * (S ω ^ 2 * Z m ω ^ 2))
          + 4 * (S ω ^ 1 * Z m ω ^ 3)) + Z m ω ^ 4 := by
      ext ω; simp only [hSdef]; rw [sum_range_succ]; ring
    have hA : Integrable (fun ω => S ω ^ 4 + 4 * (S ω ^ 3 * Z m ω ^ 1)) P :=
      hS4.add (i31.const_mul 4)
    have hB : Integrable (fun ω => (S ω ^ 4 + 4 * (S ω ^ 3 * Z m ω ^ 1))
        + 6 * (S ω ^ 2 * Z m ω ^ 2)) P := hA.add (i22.const_mul 6)
    have hC : Integrable (fun ω => ((S ω ^ 4 + 4 * (S ω ^ 3 * Z m ω ^ 1))
        + 6 * (S ω ^ 2 * Z m ω ^ 2)) + 4 * (S ω ^ 1 * Z m ω ^ 3)) P :=
      hB.add (i13.const_mul 4)
    rw [hexp, integral_add hC hZ4, integral_add hB (i13.const_mul 4),
      integral_add hA (i22.const_mul 6), integral_add hS4 (i31.const_mul 4),
      integral_const_mul, integral_const_mul, integral_const_mul, e31, e22, e13]
    have hS2 := partial_sum_second_moment Z hind hmeas hL4 sigma2 h0 h2 m
    have hS1 := partial_sum_mean Z hL4 h0 m
    simp only [hSdef, pow_one] at *
    rw [ih, hS2, hS1, h0, h2, h4]
    push_cast
    ring

include hind hmeas hL4 h0 h2 h4 in
/-- Eq. (2.5a): E (IRbar - mu)^4 = (mu4 + 3 (M - 1) sigma2^2) / M^3, with
IRbar - mu = (1/M) sum_{i < M} Z_i. -/
theorem eq_2_5a (M : ℕ) (hM : 0 < M) :
    ∫ ω, ((∑ i ∈ range M, Z i ω) / M) ^ 4 ∂P = (mu4 + 3 * (M - 1) * sigma2 ^ 2) / M ^ 3 := by
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  simp_rw [div_pow]
  rw [integral_div, partial_sum_fourth_moment Z hind hmeas hL4 sigma2 mu4 h0 h2 h4 M]
  field_simp

include hind hmeas hL4 h0 h2 in
/-- E (IRbar - mu)^2 = sigma2 / M. -/
theorem mean_second_moment (M : ℕ) (hM : 0 < M) :
    ∫ ω, ((∑ i ∈ range M, Z i ω) / M) ^ 2 ∂P = sigma2 / M := by
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  simp_rw [div_pow]
  rw [integral_div, partial_sum_second_moment Z hind hmeas hL4 sigma2 h0 h2 M]
  field_simp

include hind hmeas hL4 h0 h2 h4 in
/-- Eq. (2.5b): Var((IRbar - mu)^2) = 2 sigma^4 / M^2 + (kappa - 3) sigma^4 / M^3 with
kappa = mu4 / sigma^4, written with kappa sigma^4 = mu4 so that sigma2 = 0 is allowed. -/
theorem eq_2_5b (M : ℕ) (hM : 0 < M) :
    Var[fun ω => ((∑ i ∈ range M, Z i ω) / M) ^ 2; P]
      = 2 * sigma2 ^ 2 / M ^ 2 + (mu4 - 3 * sigma2 ^ 2) / M ^ 3 := by
  -- Var W = E W^2 - (E W)^2 with W = (IRbar - mu)^2: E W^2 is (2.5a), E W is sigma2 / M.
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hY : MemLp (fun ω => (∑ i ∈ range M, Z i ω) / M) 4 P := by
    simpa [div_eq_mul_inv] using (memLp_partial_sum Z hL4 M).mul_const ((M : ℝ)⁻¹)
  have hY2 : MemLp (fun ω => ((∑ i ∈ range M, Z i ω) / M) ^ 2) 2 P := by
    refine (memLp_two_iff_integrable_sq ?_).mpr ?_
    · exact (hY.aestronglyMeasurable.pow 2)
    · have h4i := integrable_pow_of_memLp_four hY 4 (by norm_num)
      refine h4i.congr (Filter.Eventually.of_forall fun ω => ?_)
      simp only; ring
  rw [variance_eq_sub hY2]
  have hsq : (fun ω => ((∑ i ∈ range M, Z i ω) / M) ^ 2) ^ 2
      = fun ω => ((∑ i ∈ range M, Z i ω) / M) ^ 4 := by ext ω; simp; ring
  rw [hsq, eq_2_5a Z hind hmeas hL4 sigma2 mu4 h0 h2 h4 M hM,
    mean_second_moment Z hind hmeas hL4 sigma2 h0 h2 M hM]
  field_simp
  ring

/-- T5: the gap (2.5) is const - c (mu - IRbar)^2, so its variance is c^2 times (2.5b). Its
squared ratio to (c sqrt(2) sigma^2 / M)^2 is 1 + (kappa - 3) / (2 M): the leading-order
claim, exact when kappa = 3. Stated with mu4 = kappa sigma^4 and sigma2 > 0. -/
theorem gap_sd_ratio (sigma2 kappa c M : ℝ) (hs : 0 < sigma2) (hc : c ≠ 0) (hM : 0 < M) :
    c ^ 2 * (2 * sigma2 ^ 2 / M ^ 2 + (kappa * sigma2 ^ 2 - 3 * sigma2 ^ 2) / M ^ 3)
        / (c * Real.sqrt 2 * sigma2 / M) ^ 2
      = 1 + (kappa - 3) / (2 * M) := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [div_pow, mul_pow, mul_pow, h2]
  field_simp

include hind hmeas hL4 h0 h2 h4 in
/-- T5: the variance of the gap (2.5), a - c (mu - IRbar)^2, is c^2 times (2.5b). -/
theorem gap_variance (M : ℕ) (hM : 0 < M) (a c : ℝ) :
    Var[fun ω => a - c * ((∑ i ∈ range M, Z i ω) / M) ^ 2; P]
      = c ^ 2 * (2 * sigma2 ^ 2 / M ^ 2 + (mu4 - 3 * sigma2 ^ 2) / M ^ 3) := by
  have hW : AEStronglyMeasurable (fun ω => c * ((∑ i ∈ range M, Z i ω) / M) ^ 2) P :=
    (((memLp_partial_sum Z hL4 M).aestronglyMeasurable.mul_const ((M : ℝ)⁻¹)).pow 2).const_mul c
      |>.congr (Filter.Eventually.of_forall fun ω => by simp [div_eq_mul_inv])
  rw [variance_const_sub hW, variance_const_mul, eq_2_5b Z hind hmeas hL4 sigma2 mu4 h0 h2 h4 M hM]

end Bias
