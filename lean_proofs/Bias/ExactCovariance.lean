import Bias.Expansion
import Bias.EstimatorVariance
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-!
B3'(b) in docs/precise_statements_B1_B3_B8.md: the exact covariance C_T of (3.3) and its
expansion counterpart C-tilde_T of (B3.1) satisfy T (C_T - C-tilde_T) -> 0.

How the objects appear here, for each T and omega, on R^p with the sup norm:
- `A` is H_T(betahat) - H and `A0` is H_T(beta_0) - H, continuous linear maps;
  `x` is betahat - beta_0, the random vector named delta 1 is delta_1, `R` is the bilinear
  map R.
- `m T` is E betahat - beta_0. The exact covariance is the vector
  C_T = E[A (x - m)], whose coordinate a is sum_c Cov(H_T(betahat)_ac, betahat_c), because
  betahat_c - E betahat_c = x_c - m_c.
- C-tilde_T = E[A0 delta_1 + R delta_1 delta_1], which is (B3.1): its second term is R o Sigma_T.
- The moment hypotheses are those of B3'(b): sup_T E(sqrt(T) ||.||)^q bounded for
  ||A||, ||x||, ||A0|| and ||delta_1||, with q > 2.

The proof has two parts. T (A x - A0 delta_1 - R delta_1 delta_1) -> 0 in probability by B3'(a),
and it has a bounded moment of order q/2 > 1, because every term is a product of two of the
O_p(1) quantities above; the uniform-integrability step then gives convergence of its
expectation. The difference between E[A x] and C_T is E[A m], and T ||E[A m]|| <=
E(sqrt(T) ||A||) sqrt(T) ||m||, which tends to zero because sqrt(T) (E betahat - beta_0) -> 0 (B7).
-/

open MeasureTheory Filter Topology

namespace Bias

variable {p : ℕ}

local notation "E" => Fin p → ℝ

/-- (x y)^r <= (x^(2r) + y^(2r)) / 2 for x, y >= 0. -/
theorem mul_rpow_le_half_sum (x y r : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x * y) ^ r ≤ (x ^ (2 * r) + y ^ (2 * r)) / 2 := by
  rw [Real.mul_rpow hx hy, mul_comm 2 r, Real.rpow_mul hx, Real.rpow_mul hy, Real.rpow_two,
    Real.rpow_two]
  have hxr := Real.rpow_nonneg hx r
  have hyr := Real.rpow_nonneg hy r
  nlinarith [sq_nonneg (x ^ r - y ^ r)]

/-- (a + b + c)^r <= 4^r (a^r + b^r + c^r) for a, b, c >= 0 and r >= 0, from two uses of
(a + b)^r <= 2^r (a^r + b^r). -/
theorem rpow_add_three_le (a b c r : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hr : 0 ≤ r) :
    (a + b + c) ^ r ≤ 4 ^ r * (a ^ r + b ^ r + c ^ r) := by
  have h1 := rpow_add_le_two_rpow (a + b) c r (by positivity) hc hr
  have h2 := rpow_add_le_two_rpow a b r ha hb hr
  have h4 : (4 : ℝ) ^ r = 2 ^ r * 2 ^ r := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
  have h2r : (1 : ℝ) ≤ 2 ^ r := Real.one_le_rpow (by norm_num) hr
  have hcr := Real.rpow_nonneg hc r
  have har := Real.rpow_nonneg ha r
  have hbr := Real.rpow_nonneg hb r
  calc (a + b + c) ^ r ≤ 2 ^ r * ((a + b) ^ r + c ^ r) := h1
    _ ≤ 2 ^ r * (2 ^ r * (a ^ r + b ^ r) + c ^ r) := by gcongr
    _ ≤ 2 ^ r * (2 ^ r * (a ^ r + b ^ r) + 2 ^ r * c ^ r) := by gcongr; nlinarith
    _ = 4 ^ r * (a ^ r + b ^ r + c ^ r) := by rw [h4]; ring

/-- |v_i| <= ||v|| in the sup norm. -/
theorem abs_coord_le (v : E) (i : Fin p) : |v i| ≤ ‖v‖ := by
  simpa [Real.norm_eq_abs] using norm_le_pi_norm v i

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- B3'(b): T (C_T - C-tilde_T) -> 0, coordinate by coordinate. -/
theorem B3_exact_covariance (A A0 : ℕ → Ω → (E →L[ℝ] E)) (R : E →L[ℝ] E →L[ℝ] E)
    (x δ1 : ℕ → Ω → E) (m : ℕ → E) {q C : ℝ} (hq : 2 < q)
    (hAx : ∀ T, Measurable fun ω => A T ω (x T ω))
    (hAm : ∀ T, Measurable fun ω => A T ω (m T))
    (hA0 : ∀ T, Measurable fun ω => A0 T ω (δ1 T ω))
    (hδ1 : ∀ T, Measurable (δ1 T))
    (hnA : ∀ T, Measurable fun ω => ‖A T ω‖) (hnA0 : ∀ T, Measurable fun ω => ‖A0 T ω‖)
    (hnx : ∀ T, Measurable fun ω => ‖x T ω‖)
    (hmomA : ∀ T : ℕ, Integrable (fun ω => (Real.sqrt T * ‖A T ω‖) ^ q) P ∧
      ∫ ω, (Real.sqrt T * ‖A T ω‖) ^ q ∂P ≤ C)
    (hmomx : ∀ T : ℕ, Integrable (fun ω => (Real.sqrt T * ‖x T ω‖) ^ q) P ∧
      ∫ ω, (Real.sqrt T * ‖x T ω‖) ^ q ∂P ≤ C)
    (hmomA0 : ∀ T : ℕ, Integrable (fun ω => (Real.sqrt T * ‖A0 T ω‖) ^ q) P ∧
      ∫ ω, (Real.sqrt T * ‖A0 T ω‖) ^ q ∂P ≤ C)
    (hmomδ : ∀ T : ℕ, Integrable (fun ω => (Real.sqrt T * ‖δ1 T ω‖) ^ q) P ∧
      ∫ ω, (Real.sqrt T * ‖δ1 T ω‖) ^ q ∂P ≤ C)
    (hrem : BoundedInProbability P fun (T : ℕ) ω => (T : ℝ) * Real.sqrt T *
      ‖A T ω (x T ω) - A0 T ω (δ1 T ω) - R (δ1 T ω) (δ1 T ω)‖)
    (hm : Tendsto (fun T : ℕ => Real.sqrt T * ‖m T‖) atTop (𝓝 0)) (i : Fin p) :
    Tendsto (fun T : ℕ => (T : ℝ) * ((∫ ω, A T ω (x T ω - m T) ∂P) i
      - (∫ ω, (A0 T ω (δ1 T ω) + R (δ1 T ω) (δ1 T ω)) ∂P) i)) atTop (𝓝 0) := by
  have hq0 : 0 ≤ q := by linarith
  have hr : 1 < q / 2 := by linarith
  have hT2 : ∀ T : ℕ, (T : ℝ) = Real.sqrt T * Real.sqrt T := fun T =>
    (Real.mul_self_sqrt (Nat.cast_nonneg T)).symm
  -- The scaled O_p(1) quantities, with their moments of order q.
  set a : ℕ → Ω → ℝ := fun T ω => Real.sqrt T * ‖A T ω‖
  set u : ℕ → Ω → ℝ := fun T ω => Real.sqrt T * ‖x T ω‖
  set g0 : ℕ → Ω → ℝ := fun T ω => Real.sqrt T * ‖A0 T ω‖
  set d : ℕ → Ω → ℝ := fun T ω => Real.sqrt T * ‖δ1 T ω‖
  have hd_meas : ∀ T, Measurable (d T) := fun T => measurable_const.mul (hδ1 T).norm
  -- The difference W_T = T (A x - A0 delta_1 - R delta_1 delta_1)_i.
  set W : ℕ → Ω → ℝ := fun T ω =>
    (T : ℝ) * (A T ω (x T ω) - A0 T ω (δ1 T ω) - R (δ1 T ω) (δ1 T ω)) i
  have hRmeas : ∀ T, Measurable fun ω => R (δ1 T ω) (δ1 T ω) := fun T =>
    (R.continuous₂.measurable.comp ((hδ1 T).prodMk (hδ1 T)))
  have hWmeas : ∀ T, Measurable (W T) := fun T =>
    measurable_const.mul ((measurable_pi_apply i).comp (((hAx T).sub (hA0 T)).sub (hRmeas T)))
  -- W_T -> 0 in probability: |W_T| <= T ||...|| and T^(3/2) ||...|| = O_p(1).
  have hWconv : TendstoInMeasure P W atTop 0 := by
    rw [tendstoInMeasure_iff_measureReal_norm]
    intro ε hε
    have h := tendsto_prob_ge_of_scaled_bounded (fun T => Real.sqrt T) tendsto_sqrt_nat
      (Z := fun T ω => (T : ℝ) * ‖A T ω (x T ω) - A0 T ω (δ1 T ω) - R (δ1 T ω) (δ1 T ω)‖)
      (by refine boundedInProbability_mono (fun T ω => le_of_eq ?_) hrem; ring) hε
    refine squeeze_zero (fun T => measureReal_nonneg) (fun T => measureReal_mono ?_) h
    intro ω hω
    simp only [Pi.zero_apply, sub_zero, Real.norm_eq_abs, Set.mem_ofPred_eq, W] at hω ⊢
    refine hω.trans ?_
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg T)]
    exact mul_le_mul_of_nonneg_left (abs_coord_le (A T ω (x T ω) - A0 T ω (δ1 T ω) - R (δ1 T ω) (δ1 T ω)) i)
      (Nat.cast_nonneg T)
  -- |W| <= a u + g0 d + ||R|| d^2, so |W|^(q/2) <= 4^(q/2) ((a^q + u^q)/2 + (g0^q + d^q)/2
  -- + ||R||^(q/2) d^q).
  have hpt : ∀ T ω, |W T ω| ≤ a T ω * u T ω + g0 T ω * d T ω + ‖R‖ * (d T ω * d T ω) := by
    intro T ω
    have hcoord : |W T ω| ≤ (T : ℝ) * ‖A T ω (x T ω) - A0 T ω (δ1 T ω) - R (δ1 T ω) (δ1 T ω)‖ := by
      simp only [W]
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg T)]
      exact mul_le_mul_of_nonneg_left (abs_coord_le (A T ω (x T ω) - A0 T ω (δ1 T ω) - R (δ1 T ω) (δ1 T ω)) i)
        (Nat.cast_nonneg T)
    refine hcoord.trans ?_
    have n1 := (A T ω).le_opNorm (x T ω)
    have n2 := (A0 T ω).le_opNorm (δ1 T ω)
    have n3 := R.le_opNorm₂ (δ1 T ω) (δ1 T ω)
    have hsum : ‖A T ω (x T ω) - A0 T ω (δ1 T ω) - R (δ1 T ω) (δ1 T ω)‖
        ≤ ‖A T ω‖ * ‖x T ω‖ + ‖A0 T ω‖ * ‖δ1 T ω‖ + ‖R‖ * ‖δ1 T ω‖ * ‖δ1 T ω‖ := by
      calc _ ≤ ‖A T ω (x T ω) - A0 T ω (δ1 T ω)‖ + ‖R (δ1 T ω) (δ1 T ω)‖ := norm_sub_le _ _
        _ ≤ ‖A T ω (x T ω)‖ + ‖A0 T ω (δ1 T ω)‖ + ‖R (δ1 T ω) (δ1 T ω)‖ := by
            gcongr; exact norm_sub_le _ _
        _ ≤ _ := by linarith
    calc (T : ℝ) * ‖A T ω (x T ω) - A0 T ω (δ1 T ω) - R (δ1 T ω) (δ1 T ω)‖
        ≤ (T : ℝ) * (‖A T ω‖ * ‖x T ω‖ + ‖A0 T ω‖ * ‖δ1 T ω‖
          + ‖R‖ * ‖δ1 T ω‖ * ‖δ1 T ω‖) := by gcongr
      _ = a T ω * u T ω + g0 T ω * d T ω + ‖R‖ * (d T ω * d T ω) := by
          simp only [a, u, g0, d]
          linear_combination (‖A T ω‖ * ‖x T ω‖ + ‖A0 T ω‖ * ‖δ1 T ω‖
            + ‖R‖ * ‖δ1 T ω‖ * ‖δ1 T ω‖) * hT2 T
  have ha0 : ∀ T ω, 0 ≤ a T ω := fun T ω => by positivity
  have hu0 : ∀ T ω, 0 ≤ u T ω := fun T ω => by positivity
  have hg00 : ∀ T ω, 0 ≤ g0 T ω := fun T ω => by positivity
  have hd0 : ∀ T ω, 0 ≤ d T ω := fun T ω => by positivity
  have hdq : ∀ T ω, (d T ω * d T ω) ^ (q / 2) = d T ω ^ q := fun T ω => by
    rw [← sq, sq_rpow_half _ _ (hd0 T ω)]
  -- Dominating function K (a^q + u^q + g0^q + d^q), K = 4^(q/2) (1 + ||R||^(q/2)).
  set K : ℝ := 4 ^ (q / 2) * (1 + ‖R‖ ^ (q / 2)) with hK
  have hK0 : 0 ≤ K := by positivity
  set Gdom : ℕ → Ω → ℝ := fun T ω => K * (a T ω ^ q + u T ω ^ q + g0 T ω ^ q + d T ω ^ q)
  have hWdom : ∀ T ω, |W T ω| ^ (q / 2) ≤ Gdom T ω := by
    intro T ω
    have hq2 : 0 ≤ q / 2 := by linarith
    have h2q : 2 * (q / 2) = q := by ring
    have e1 := mul_rpow_le_half_sum (a T ω) (u T ω) (q / 2) (ha0 T ω) (hu0 T ω)
    have e2 := mul_rpow_le_half_sum (g0 T ω) (d T ω) (q / 2) (hg00 T ω) (hd0 T ω)
    rw [h2q] at e1 e2
    have e3 : (‖R‖ * (d T ω * d T ω)) ^ (q / 2) = ‖R‖ ^ (q / 2) * d T ω ^ q := by
      rw [Real.mul_rpow (norm_nonneg R) (mul_nonneg (hd0 T ω) (hd0 T ω)), hdq]
    have haq := Real.rpow_nonneg (ha0 T ω) q
    have huq := Real.rpow_nonneg (hu0 T ω) q
    have hgq := Real.rpow_nonneg (hg00 T ω) q
    have hdq' := Real.rpow_nonneg (hd0 T ω) q
    have hRq : 0 ≤ ‖R‖ ^ (q / 2) := by positivity
    have h4 : 0 ≤ (4 : ℝ) ^ (q / 2) := by positivity
    calc |W T ω| ^ (q / 2)
        ≤ (a T ω * u T ω + g0 T ω * d T ω + ‖R‖ * (d T ω * d T ω)) ^ (q / 2) :=
          Real.rpow_le_rpow (abs_nonneg _) (hpt T ω) hq2
      _ ≤ 4 ^ (q / 2) * ((a T ω * u T ω) ^ (q / 2) + (g0 T ω * d T ω) ^ (q / 2)
          + (‖R‖ * (d T ω * d T ω)) ^ (q / 2)) :=
          rpow_add_three_le _ _ _ _ (by positivity) (by positivity) (by positivity) hq2
      _ ≤ 4 ^ (q / 2) * ((a T ω ^ q + u T ω ^ q) / 2 + (g0 T ω ^ q + d T ω ^ q) / 2
          + ‖R‖ ^ (q / 2) * d T ω ^ q) := by rw [e3]; gcongr
      _ ≤ Gdom T ω := by
          simp only [Gdom, hK]
          rw [mul_assoc]
          apply mul_le_mul_of_nonneg_left _ h4
          nlinarith [mul_nonneg hRq haq, mul_nonneg hRq huq, mul_nonneg hRq hgq]
  have hsum4 : ∀ T, Integrable (fun ω => a T ω ^ q + u T ω ^ q + g0 T ω ^ q + d T ω ^ q) P :=
    fun T => (((hmomA T).1.add (hmomx T).1).add (hmomA0 T).1).add (hmomδ T).1
  have hGint : ∀ T, Integrable (Gdom T) P := fun T => (hsum4 T).const_mul K
  have hGC : ∀ T, ∫ ω, Gdom T ω ∂P ≤ K * (C + C + C + C) := by
    intro T
    have i1 : Integrable (fun ω => a T ω ^ q + u T ω ^ q) P := (hmomA T).1.add (hmomx T).1
    have i2 : Integrable (fun ω => a T ω ^ q + u T ω ^ q + g0 T ω ^ q) P := i1.add (hmomA0 T).1
    simp only [Gdom]
    rw [integral_const_mul, integral_add i2 (hmomδ T).1, integral_add i1 (hmomA0 T).1,
      integral_add (hmomA T).1 (hmomx T).1]
    exact mul_le_mul_of_nonneg_left (by linarith [(hmomA T).2, (hmomx T).2, (hmomA0 T).2,
      (hmomδ T).2]) hK0
  have hWmom := fun T => integrable_of_nonneg_le ((measurable_abs_comp (hWmeas T)).pow_const _)
    (hGint T) (fun ω => Real.rpow_nonneg (abs_nonneg _) _) (hWdom T)
  have hlimW := tendsto_integral_of_tendstoInMeasure hWmeas hWconv hr (fun T => (hWmom T).1)
    fun T => (hWmom T).2.trans (hGC T)
  -- Integrability of the pieces. For y >= 0 and q > 2, y <= 1 + y^q and y^2 <= 1 + y^q.
  have hy1 : ∀ y : ℝ, 0 ≤ y → y ≤ 1 + y ^ q := fun y hy => by
    rcases le_total y 1 with h | h
    · linarith [Real.rpow_nonneg hy q]
    · have : y ^ (1 : ℝ) ≤ y ^ q := Real.rpow_le_rpow_of_exponent_le h (by linarith)
      rw [Real.rpow_one] at this; linarith
  have hy2 : ∀ y : ℝ, 0 ≤ y → y ^ 2 ≤ 1 + y ^ q := fun y hy => by
    rcases le_total y 1 with h | h
    · have : y ^ 2 ≤ 1 := by nlinarith
      linarith [Real.rpow_nonneg hy q]
    · have : y ^ (2 : ℝ) ≤ y ^ q := Real.rpow_le_rpow_of_exponent_le h hq.le
      rw [Real.rpow_two] at this; linarith
  have hsq : ∀ (z : ℕ → Ω → ℝ), (∀ T, Measurable (z T)) → (∀ T ω, 0 ≤ z T ω) →
      (∀ T, Integrable (fun ω => z T ω ^ q) P) → ∀ T, Integrable (fun ω => z T ω ^ 2) P :=
    fun z hz hz0 hzq T => (integrable_of_nonneg_le ((hz T).pow_const 2)
      ((integrable_const 1).add (hzq T)) (fun ω => by positivity)
      fun ω => hy2 _ (hz0 T ω)).1
  have hlin : ∀ (z : ℕ → Ω → ℝ), (∀ T, Measurable (z T)) → (∀ T ω, 0 ≤ z T ω) →
      (∀ T, Integrable (fun ω => z T ω ^ q) P) → ∀ T, Integrable (z T) P :=
    fun z hz hz0 hzq T => (integrable_of_nonneg_le (hz T)
      ((integrable_const 1).add (hzq T)) (hz0 T) fun ω => hy1 _ (hz0 T ω)).1
  have ha_meas : ∀ T, Measurable (a T) := fun T => measurable_const.mul (hnA T)
  have hu_meas : ∀ T, Measurable (u T) := fun T => measurable_const.mul (hnx T)
  have hg_meas : ∀ T, Measurable (g0 T) := fun T => measurable_const.mul (hnA0 T)
  have hprod : ∀ (y z : ℕ → Ω → ℝ), (∀ T, Measurable (y T)) → (∀ T, Measurable (z T)) →
      (∀ T ω, 0 ≤ y T ω) → (∀ T ω, 0 ≤ z T ω) → (∀ T, Integrable (fun ω => y T ω ^ q) P) →
      (∀ T, Integrable (fun ω => z T ω ^ q) P) → ∀ T, Integrable (fun ω => y T ω * z T ω) P :=
    fun y z hy hz hy0 hz0 hyq hzq T => (integrable_of_nonneg_le ((hy T).mul (hz T))
      (((hsq y hy hy0 hyq T).add (hsq z hz hz0 hzq T)).div_const 2)
      (fun ω => mul_nonneg (hy0 T ω) (hz0 T ω))
      fun ω => show y T ω * z T ω ≤ (y T ω ^ 2 + z T ω ^ 2) / 2 by
        nlinarith [sq_nonneg (y T ω - z T ω)]).1
  have hau := hprod a u ha_meas hu_meas ha0 hu0 (fun T => (hmomA T).1) (fun T => (hmomx T).1)
  have hgd := hprod g0 d hg_meas hd_meas hg00 hd0 (fun T => (hmomA0 T).1) (fun T => (hmomδ T).1)
  have hdd := hprod d d hd_meas hd_meas hd0 hd0 (fun T => (hmomδ T).1) (fun T => (hmomδ T).1)
  have haint := hlin a ha_meas ha0 (fun T => (hmomA T).1)
  have haC : ∀ T, ∫ ω, a T ω ∂P ≤ 1 + C := fun T => by
    have hb : Integrable (fun ω => 1 + a T ω ^ q) P := (integrable_const 1).add (hmomA T).1
    have h := (integrable_of_nonneg_le (ha_meas T) hb (ha0 T) fun ω => hy1 _ (ha0 T ω)).2
    rw [integral_add (integrable_const 1) (hmomA T).1] at h
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h
    linarith [(hmomA T).2]
  -- For T >= 1, ||A|| <= sqrt(T) ||A|| and so on, which makes the vector-valued pieces
  -- integrable.
  have hscale : ∀ T : ℕ, 1 ≤ Real.sqrt T → ∀ y : ℝ, 0 ≤ y → y ≤ Real.sqrt T * y :=
    fun T hT y hy => by nlinarith
  have hAx_int : ∀ T : ℕ, 1 ≤ Real.sqrt T → Integrable (fun ω => A T ω (x T ω)) P :=
    fun T hT => (hau T).mono' (hAx T).aestronglyMeasurable (Eventually.of_forall fun ω =>
      ((A T ω).le_opNorm _).trans (mul_le_mul (hscale T hT _ (norm_nonneg _))
        (hscale T hT _ (norm_nonneg _)) (norm_nonneg _) (ha0 T ω)))
  have hAm_int : ∀ T : ℕ, 1 ≤ Real.sqrt T → Integrable (fun ω => A T ω (m T)) P :=
    fun T hT => ((haint T).mul_const ‖m T‖).mono' (hAm T).aestronglyMeasurable
      (Eventually.of_forall fun ω => ((A T ω).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hscale T hT _ (norm_nonneg _)) (norm_nonneg _)))
  have hLead_int : ∀ T : ℕ, 1 ≤ Real.sqrt T →
      Integrable (fun ω => A0 T ω (δ1 T ω) + R (δ1 T ω) (δ1 T ω)) P :=
    fun T hT => ((hgd T).add ((hdd T).const_mul ‖R‖)).mono'
      ((hA0 T).add (hRmeas T)).aestronglyMeasurable (Eventually.of_forall fun ω => by
        have h1 := (A0 T ω).le_opNorm (δ1 T ω)
        have h2 := R.le_opNorm₂ (δ1 T ω) (δ1 T ω)
        have s1 : ‖A0 T ω‖ * ‖δ1 T ω‖ ≤ g0 T ω * d T ω :=
          mul_le_mul (hscale T hT _ (norm_nonneg _)) (hscale T hT _ (norm_nonneg _))
            (norm_nonneg _) (hg00 T ω)
        have s2 : ‖δ1 T ω‖ * ‖δ1 T ω‖ ≤ d T ω * d T ω :=
          mul_le_mul (hscale T hT _ (norm_nonneg _)) (hscale T hT _ (norm_nonneg _))
            (norm_nonneg _) (hd0 T ω)
        have s3 : ‖R‖ * ‖δ1 T ω‖ * ‖δ1 T ω‖ ≤ ‖R‖ * (d T ω * d T ω) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left s2 (norm_nonneg R)
        calc ‖A0 T ω (δ1 T ω) + R (δ1 T ω) (δ1 T ω)‖
            ≤ ‖A0 T ω (δ1 T ω)‖ + ‖R (δ1 T ω) (δ1 T ω)‖ := norm_add_le _ _
          _ ≤ g0 T ω * d T ω + ‖R‖ * (d T ω * d T ω) := by linarith)
  -- The covariance correction: T |E[(A m)_i]| <= (1 + C) sqrt(T) ||m|| -> 0.
  have hcorr : Tendsto (fun T : ℕ => (T : ℝ) * (∫ ω, A T ω (m T) ∂P) i) atTop (𝓝 0) := by
    have hlim : Tendsto (fun T : ℕ => (1 + C) * (Real.sqrt T * ‖m T‖)) atTop (𝓝 0) := by
      simpa using hm.const_mul (1 + C)
    refine squeeze_zero_norm (fun T => ?_) hlim
    have hcoord : ‖(T : ℝ) * (∫ ω, A T ω (m T) ∂P) i‖ ≤ (T : ℝ) * ‖∫ ω, A T ω (m T) ∂P‖ := by
      rw [norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg T)]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm _ i) (Nat.cast_nonneg T)
    have hpt : ∀ ω, (T : ℝ) * ‖A T ω (m T)‖ ≤ a T ω * (Real.sqrt T * ‖m T‖) := fun ω => by
      have := mul_le_mul_of_nonneg_left ((A T ω).le_opNorm (m T)) (Nat.cast_nonneg (α := ℝ) T)
      refine this.trans (le_of_eq ?_)
      simp only [a]
      linear_combination (‖A T ω‖ * ‖m T‖) * hT2 T
    calc ‖(T : ℝ) * (∫ ω, A T ω (m T) ∂P) i‖ ≤ (T : ℝ) * ‖∫ ω, A T ω (m T) ∂P‖ := hcoord
      _ ≤ (T : ℝ) * ∫ ω, ‖A T ω (m T)‖ ∂P :=
          mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (Nat.cast_nonneg T)
      _ = ∫ ω, (T : ℝ) * ‖A T ω (m T)‖ ∂P := (integral_const_mul _ _).symm
      _ ≤ ∫ ω, a T ω * (Real.sqrt T * ‖m T‖) ∂P :=
          integral_mono_of_nonneg (Eventually.of_forall fun ω => by positivity)
            ((haint T).mul_const _) (Eventually.of_forall hpt)
      _ = (∫ ω, a T ω ∂P) * (Real.sqrt T * ‖m T‖) := integral_mul_const _ _
      _ ≤ (1 + C) * (Real.sqrt T * ‖m T‖) :=
          mul_le_mul_of_nonneg_right (haC T) (by positivity)
  -- Assemble: for T >= 1, T ((E[A (x - m)])_i - (E Lead)_i) = E W_T - T (E[A m])_i.
  have hlim := hlimW.sub hcorr
  rw [sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with T hT1
  have hsT : 1 ≤ Real.sqrt T := by rw [Real.one_le_sqrt]; exact_mod_cast hT1
  have hAxi := hAx_int T hsT
  have hAmi := hAm_int T hsT
  have hLi := hLead_int T hsT
  have hW_eq : ∫ ω, W T ω ∂P = (T : ℝ) * ((∫ ω, A T ω (x T ω) ∂P) i
      - (∫ ω, (A0 T ω (δ1 T ω) + R (δ1 T ω) (δ1 T ω)) ∂P) i) := by
    have hfun : (fun ω => W T ω) = fun ω => (T : ℝ) * (A T ω (x T ω) i
        - (A0 T ω (δ1 T ω) + R (δ1 T ω) (δ1 T ω)) i) := by
      ext ω; simp only [W, Pi.sub_apply, Pi.add_apply]; ring
    rw [hfun, integral_const_mul, integral_sub (integrable_pi_iff.mp hAxi i)
      (integrable_pi_iff.mp hLi i), eval_integral (integrable_pi_iff.mp hAxi) i,
      eval_integral (integrable_pi_iff.mp hLi) i]
  have hsplit : ∫ ω, A T ω (x T ω - m T) ∂P = (∫ ω, A T ω (x T ω) ∂P) - ∫ ω, A T ω (m T) ∂P := by
    simp_rw [map_sub]
    exact integral_sub hAxi hAmi
  rw [hW_eq, hsplit, Pi.sub_apply]
  ring

end Bias
