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

/-! The variance of the reference sample variance, used in T5 to compare the own-deviation
variance term with subtracting sigma-hat^2. With Q_m = Z_0^2 + ... + Z_{m-1}^2, the sample
variance of the first M runs is (Q_M - S_M^2 / M) / (M - 1), so its variance needs
E Q_M^2, E[Q_M S_M^2] and E S_M^4. The first two come by the same induction as E S_m^4, with
the pair (S_m, Q_m) independent of Z_m. -/

include hind hmeas in
/-- The pair (S_m, Q_m) is independent of Z_m. -/
theorem indepFun_sums_next (m : ℕ) :
    IndepFun (fun ω => (∑ i ∈ range m, Z i ω, ∑ i ∈ range m, Z i ω ^ 2)) (Z m) P := by
  have h := hind.indepFun_finset (range m) {m} (by simp) hmeas
  have hφ : Measurable fun v : (range m) → ℝ => (∑ i, v i, ∑ i, v i ^ 2) :=
    (Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)).prodMk
      (Finset.measurable_sum _ (fun i _ => (measurable_pi_apply i).pow_const 2))
  have hψ : Measurable fun v : ({m} : Finset ℕ) → ℝ => v ⟨m, by simp⟩ :=
    measurable_pi_apply _
  have h' := h.comp hφ hψ
  convert h' using 1
  · funext ω
    simp only [Function.comp_apply]
    rw [Finset.sum_coe_sort (range m) (fun i => Z i ω),
      Finset.sum_coe_sort (range m) (fun i => Z i ω ^ 2)]
  · rfl

include hind hmeas hL4 in
/-- E[F(S_m, Q_m) Z_m^c] = E[F(S_m, Q_m)] E[Z_m^c], with the product integrable. -/
theorem pair_moment (m : ℕ) (F : ℝ × ℝ → ℝ) (hF : Measurable F)
    (hFi : Integrable (fun ω => F (∑ i ∈ range m, Z i ω, ∑ i ∈ range m, Z i ω ^ 2)) P)
    (c : ℕ) (hc : c ≤ 4) :
    Integrable (fun ω => F (∑ i ∈ range m, Z i ω, ∑ i ∈ range m, Z i ω ^ 2) * Z m ω ^ c) P ∧
    ∫ ω, F (∑ i ∈ range m, Z i ω, ∑ i ∈ range m, Z i ω ^ 2) * Z m ω ^ c ∂P
      = (∫ ω, F (∑ i ∈ range m, Z i ω, ∑ i ∈ range m, Z i ω ^ 2) ∂P) * ∫ ω, Z m ω ^ c ∂P := by
  have hI := (indepFun_sums_next Z hind hmeas m).comp hF (measurable_id.pow_const c)
  have hZc := integrable_pow_of_memLp_four (hL4 m) c hc
  exact ⟨hI.integrable_mul hFi hZc,
    hI.integral_fun_mul_eq_mul_integral hFi.aestronglyMeasurable hZc.aestronglyMeasurable⟩

/-- A variable with a finite fourth moment has a square with a finite second moment. -/
theorem memLp_sq_of_memLp_four {f : Ω → ℝ} (hf : MemLp f 4 P) :
    MemLp (fun ω => f ω ^ 2) 2 P := by
  refine (memLp_two_iff_integrable_sq (hf.aestronglyMeasurable.pow 2)).mpr ?_
  refine (integrable_pow_of_memLp_four hf 4 (by norm_num)).congr
    (Filter.Eventually.of_forall fun ω => ?_)
  simp only [Pi.pow_apply]
  ring

include hL4 in
/-- Q_m has a finite second moment. -/
theorem memLp_sum_sq (m : ℕ) : MemLp (fun ω => ∑ i ∈ range m, Z i ω ^ 2) 2 P :=
  memLp_finsetSum (range m) (fun i _ => memLp_sq_of_memLp_four (hL4 i))

include hL4 h2 in
/-- E Q_m = m sigma2. -/
theorem sum_sq_mean (m : ℕ) : ∫ ω, ∑ i ∈ range m, Z i ω ^ 2 ∂P = m * sigma2 := by
  rw [integral_finsetSum _ (fun i _ => integrable_pow_of_memLp_four (hL4 i) 2 (by norm_num))]
  simp [h2]

include hind hmeas hL4 h2 h4 in
/-- E Q_m^2 = m mu4 + m (m - 1) sigma2^2. -/
theorem sum_sq_second_moment (m : ℕ) :
    ∫ ω, (∑ i ∈ range m, Z i ω ^ 2) ^ 2 ∂P = m * mu4 + m * (m - 1) * sigma2 ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    -- (Q + Z^2)^2 = Q^2 + 2 Q Z^2 + Z^4 and E[Q Z^2] = m sigma2 * sigma2.
    have hQ := memLp_sum_sq Z hL4 m
    obtain ⟨i2, e2⟩ := pair_moment Z hind hmeas hL4 m (fun x => x.2) measurable_snd
      (hQ.integrable (by norm_num)) 2 (by norm_num)
    have i2' : Integrable (fun ω => (∑ i ∈ range m, Z i ω ^ 2) * Z m ω ^ 2) P := i2
    have e2' : ∫ ω, (∑ i ∈ range m, Z i ω ^ 2) * Z m ω ^ 2 ∂P
        = (∫ ω, ∑ i ∈ range m, Z i ω ^ 2 ∂P) * ∫ ω, Z m ω ^ 2 ∂P := e2
    have hQ2 : Integrable (fun ω => (∑ i ∈ range m, Z i ω ^ 2) ^ 2) P :=
      (memLp_two_iff_integrable_sq hQ.aestronglyMeasurable).mp hQ
    have hZ4 := integrable_pow_of_memLp_four (hL4 m) 4 (by norm_num)
    have hexp : (fun ω => (∑ i ∈ range (m + 1), Z i ω ^ 2) ^ 2) = fun ω =>
        ((∑ i ∈ range m, Z i ω ^ 2) ^ 2 + 2 * ((∑ i ∈ range m, Z i ω ^ 2) * Z m ω ^ 2))
          + Z m ω ^ 4 := by
      ext ω; rw [sum_range_succ]; ring
    have hA : Integrable (fun ω => (∑ i ∈ range m, Z i ω ^ 2) ^ 2
        + 2 * ((∑ i ∈ range m, Z i ω ^ 2) * Z m ω ^ 2)) P := hQ2.add (i2'.const_mul 2)
    rw [hexp, integral_add hA hZ4, integral_add hQ2 (i2'.const_mul 2),
      integral_const_mul, e2', ih, sum_sq_mean Z hL4 sigma2 h2 m, h2, h4]
    push_cast
    ring

include hind hmeas hL4 h0 h2 h4 in
/-- E[Q_m S_m^2] = m mu4 + m (m - 1) sigma2^2. -/
theorem sum_sq_partial_sum_sq_moment (m : ℕ) :
    ∫ ω, (∑ i ∈ range m, Z i ω ^ 2) * (∑ i ∈ range m, Z i ω) ^ 2 ∂P
      = m * mu4 + m * (m - 1) * sigma2 ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    -- (Q + Z^2)(S + Z)^2 = Q S^2 + 2 (Q S) Z + Q Z^2 + S^2 Z^2 + 2 S Z^3 + Z^4; the terms with
    -- one factor Z or one factor S have mean zero.
    have hQ := memLp_sum_sq Z hL4 m
    have hS4 := memLp_partial_sum Z hL4 m
    have hS2 : MemLp (fun ω => ∑ i ∈ range m, Z i ω) 2 P := hS4.mono_exponent (by norm_num)
    have hSS := memLp_sq_of_memLp_four hS4
    have hQS : Integrable (fun ω => (∑ i ∈ range m, Z i ω ^ 2) * ∑ i ∈ range m, Z i ω) P :=
      hQ.integrable_mul hS2
    have hQSS : Integrable (fun ω => (∑ i ∈ range m, Z i ω ^ 2) * (∑ i ∈ range m, Z i ω) ^ 2) P :=
      hQ.integrable_mul hSS
    obtain ⟨i1, e1⟩ := pair_moment Z hind hmeas hL4 m (fun x => x.2 * x.1)
      (measurable_snd.mul measurable_fst) hQS 1 (by norm_num)
    obtain ⟨i2, e2⟩ := pair_moment Z hind hmeas hL4 m (fun x => x.2) measurable_snd
      (hQ.integrable (by norm_num)) 2 (by norm_num)
    have i1' : Integrable (fun ω => ((∑ i ∈ range m, Z i ω ^ 2) * ∑ i ∈ range m, Z i ω)
        * Z m ω ^ 1) P := i1
    have e1' : ∫ ω, ((∑ i ∈ range m, Z i ω ^ 2) * ∑ i ∈ range m, Z i ω) * Z m ω ^ 1 ∂P
        = (∫ ω, (∑ i ∈ range m, Z i ω ^ 2) * ∑ i ∈ range m, Z i ω ∂P)
          * ∫ ω, Z m ω ^ 1 ∂P := e1
    have i2' : Integrable (fun ω => (∑ i ∈ range m, Z i ω ^ 2) * Z m ω ^ 2) P := i2
    have e2' : ∫ ω, (∑ i ∈ range m, Z i ω ^ 2) * Z m ω ^ 2 ∂P
        = (∫ ω, ∑ i ∈ range m, Z i ω ^ 2 ∂P) * ∫ ω, Z m ω ^ 2 ∂P := e2
    obtain ⟨i22, e22⟩ := product_moment Z hind hmeas hL4 m 2 2 (by norm_num) (by norm_num)
    obtain ⟨i13, e13⟩ := product_moment Z hind hmeas hL4 m 1 3 (by norm_num) (by norm_num)
    have hZ4 := integrable_pow_of_memLp_four (hL4 m) 4 (by norm_num)
    have hexp : (fun ω => (∑ i ∈ range (m + 1), Z i ω ^ 2) * (∑ i ∈ range (m + 1), Z i ω) ^ 2)
        = fun ω => (((((∑ i ∈ range m, Z i ω ^ 2) * (∑ i ∈ range m, Z i ω) ^ 2
          + 2 * (((∑ i ∈ range m, Z i ω ^ 2) * ∑ i ∈ range m, Z i ω) * Z m ω ^ 1))
          + (∑ i ∈ range m, Z i ω ^ 2) * Z m ω ^ 2)
          + (∑ i ∈ range m, Z i ω) ^ 2 * Z m ω ^ 2)
          + 2 * ((∑ i ∈ range m, Z i ω) ^ 1 * Z m ω ^ 3)) + Z m ω ^ 4 := by
      ext ω; rw [sum_range_succ, sum_range_succ]; ring
    have hA : Integrable (fun ω => (∑ i ∈ range m, Z i ω ^ 2) * (∑ i ∈ range m, Z i ω) ^ 2
        + 2 * (((∑ i ∈ range m, Z i ω ^ 2) * ∑ i ∈ range m, Z i ω) * Z m ω ^ 1)) P :=
      hQSS.add (i1'.const_mul 2)
    have hB : Integrable (fun ω => ((∑ i ∈ range m, Z i ω ^ 2) * (∑ i ∈ range m, Z i ω) ^ 2
        + 2 * (((∑ i ∈ range m, Z i ω ^ 2) * ∑ i ∈ range m, Z i ω) * Z m ω ^ 1))
        + (∑ i ∈ range m, Z i ω ^ 2) * Z m ω ^ 2) P := hA.add i2'
    have hC : Integrable (fun ω => (((∑ i ∈ range m, Z i ω ^ 2) * (∑ i ∈ range m, Z i ω) ^ 2
        + 2 * (((∑ i ∈ range m, Z i ω ^ 2) * ∑ i ∈ range m, Z i ω) * Z m ω ^ 1))
        + (∑ i ∈ range m, Z i ω ^ 2) * Z m ω ^ 2)
        + (∑ i ∈ range m, Z i ω) ^ 2 * Z m ω ^ 2) P := hB.add i22
    have hD : Integrable (fun ω => ((((∑ i ∈ range m, Z i ω ^ 2) * (∑ i ∈ range m, Z i ω) ^ 2
        + 2 * (((∑ i ∈ range m, Z i ω ^ 2) * ∑ i ∈ range m, Z i ω) * Z m ω ^ 1))
        + (∑ i ∈ range m, Z i ω ^ 2) * Z m ω ^ 2)
        + (∑ i ∈ range m, Z i ω) ^ 2 * Z m ω ^ 2)
        + 2 * ((∑ i ∈ range m, Z i ω) ^ 1 * Z m ω ^ 3)) P := hC.add (i13.const_mul 2)
    rw [hexp, integral_add hD hZ4, integral_add hC (i13.const_mul 2), integral_add hB i22,
      integral_add hA i2', integral_add hQSS (i1'.const_mul 2), integral_const_mul,
      integral_const_mul, e1', e2', e22, e13, ih, sum_sq_mean Z hL4 sigma2 h2 m,
      partial_sum_second_moment Z hind hmeas hL4 sigma2 h0 h2 m]
    simp only [pow_one, partial_sum_mean Z hL4 h0 m, h0, h2, h4]
    push_cast
    ring

include hind hmeas hL4 h0 h2 h4 in
/-- T5: the sample variance s2 = (1/(M-1)) sum_{i<M} (Z_i - Zbar)^2 of M runs has mean sigma2
and variance mu4 / M - sigma2^2 (M - 3) / (M (M - 1)), exactly. With mu4 = kappa sigma^4 its
leading term is (kappa - 1) sigma^4 / M. -/
theorem sample_variance_moments (M : ℕ) (hM : 2 ≤ M) :
    ∫ ω, (∑ i ∈ range M, (Z i ω - (∑ j ∈ range M, Z j ω) / M) ^ 2) / (M - 1) ∂P = sigma2 ∧
    Var[fun ω => (∑ i ∈ range M, (Z i ω - (∑ j ∈ range M, Z j ω) / M) ^ 2) / (M - 1); P]
      = mu4 / M - sigma2 ^ 2 * (M - 3) / (M * (M - 1)) := by
  have hMr : (M : ℝ) ≠ 0 := by positivity
  have hM1 : (M : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ M := by exact_mod_cast hM
    linarith
  -- sum_i (Z_i - S/M)^2 = Q - S^2 / M.
  have hid : (fun ω => (∑ i ∈ range M, (Z i ω - (∑ j ∈ range M, Z j ω) / M) ^ 2) / (M - 1))
      = fun ω => (∑ i ∈ range M, Z i ω ^ 2 - (∑ i ∈ range M, Z i ω) ^ 2 / M) / (M - 1) := by
    funext ω
    congr 1
    have h : ∑ i ∈ range M, (Z i ω - (∑ j ∈ range M, Z j ω) / M) ^ 2
        = ∑ i ∈ range M, (Z i ω ^ 2 - 2 * ((∑ j ∈ range M, Z j ω) / M) * Z i ω
          + ((∑ j ∈ range M, Z j ω) / M) ^ 2) := sum_congr rfl (fun i _ => by ring)
    rw [h, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
    field_simp
    ring
  have hQ := memLp_sum_sq Z hL4 M
  have hS4 := memLp_partial_sum Z hL4 M
  have hSS := memLp_sq_of_memLp_four hS4
  have hQi := hQ.integrable (by norm_num)
  have hSSi := hSS.integrable (by norm_num)
  have hQ2 : Integrable (fun ω => (∑ i ∈ range M, Z i ω ^ 2) ^ 2) P :=
    (memLp_two_iff_integrable_sq hQ.aestronglyMeasurable).mp hQ
  have hQSS : Integrable (fun ω => (∑ i ∈ range M, Z i ω ^ 2) * (∑ i ∈ range M, Z i ω) ^ 2) P :=
    hQ.integrable_mul hSS
  have hS4i := integrable_pow_of_memLp_four hS4 4 (by norm_num)
  have hmean : ∫ ω, (∑ i ∈ range M, Z i ω ^ 2 - (∑ i ∈ range M, Z i ω) ^ 2 / M) / (M - 1) ∂P
      = sigma2 := by
    rw [integral_div, integral_sub hQi (hSSi.div_const _), integral_div,
      sum_sq_mean Z hL4 sigma2 h2 M, partial_sum_second_moment Z hind hmeas hL4 sigma2 h0 h2 M]
    field_simp
  refine ⟨by rw [hid]; exact hmean, ?_⟩
  have hmem : MemLp (fun ω => (∑ i ∈ range M, Z i ω ^ 2 - (∑ i ∈ range M, Z i ω) ^ 2 / M)
      / (M - 1)) 2 P := by
    simpa [div_eq_mul_inv] using (hQ.sub (hSS.mul_const ((M : ℝ)⁻¹))).mul_const (((M : ℝ) - 1)⁻¹)
  rw [hid, variance_eq_sub hmem]
  have hsq : (fun ω => (∑ i ∈ range M, Z i ω ^ 2 - (∑ i ∈ range M, Z i ω) ^ 2 / M)
      / (M - 1)) ^ 2 = fun ω => ((∑ i ∈ range M, Z i ω ^ 2) ^ 2
        - (2 / M) * ((∑ i ∈ range M, Z i ω ^ 2) * (∑ i ∈ range M, Z i ω) ^ 2)
        + (1 / M ^ 2) * (∑ i ∈ range M, Z i ω) ^ 4) / (M - 1) ^ 2 := by
    funext ω
    simp only [Pi.pow_apply]
    field_simp
    ring
  have hE2 : ∫ ω, (∑ i ∈ range M, Z i ω ^ 2 - (∑ i ∈ range M, Z i ω) ^ 2 / M) / (M - 1) ∂P
      = sigma2 := hmean
  have hX : Integrable (fun ω => (∑ i ∈ range M, Z i ω ^ 2) ^ 2
      - (2 / M) * ((∑ i ∈ range M, Z i ω ^ 2) * (∑ i ∈ range M, Z i ω) ^ 2)) P :=
    hQ2.sub (hQSS.const_mul _)
  have hY : Integrable (fun ω => (1 / M ^ 2) * (∑ i ∈ range M, Z i ω) ^ 4) P :=
    hS4i.const_mul _
  rw [hsq, hE2, integral_div, integral_add hX hY,
    integral_sub hQ2 (hQSS.const_mul _), integral_const_mul, integral_const_mul,
    sum_sq_second_moment Z hind hmeas hL4 sigma2 mu4 h2 h4 M,
    sum_sq_partial_sum_sq_moment Z hind hmeas hL4 sigma2 mu4 h0 h2 h4 M,
    partial_sum_fourth_moment Z hind hmeas hL4 sigma2 mu4 h0 h2 h4 M]
  field_simp
  ring

end Bias
