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
- `B3_exact_covariance_of_uniformlyIntegrable` has the hypotheses of Proposition A.1(b) of the
  full document: the coordinates of T A x, T A0 delta_1 and T R delta_1 delta_1 uniformly
  integrable and sup_T E(sqrt(T) ||A||) finite (property (P3)), and T times the remainder of
  (A.4) tending to zero in probability, which `B3_expansion_remainder_of_tendsto` gives with
  R_T(beta_0) -> R in probability.
- `B3_exact_covariance` has the sufficient conditions: sup_T E(sqrt(T) ||.||)^q bounded for
  ||A||, ||x||, ||A0|| and ||delta_1|| with q > 2, which give (P3) by
  `uniformlyIntegrable_of_le_mul`, and the O_p(T^(-3/2)) remainder of B3'(a).

The proof has two parts. T (A x - A0 delta_1 - R delta_1 delta_1) tends to zero in probability
and is uniformly integrable, so its expectation tends to zero by Vitali's theorem. The
difference between E[A x] and C_T is E[A m], and T ||E[A m]|| <= E(sqrt(T) ||A||) sqrt(T) ||m||,
which tends to zero because sqrt(T) (E betahat - beta_0) -> 0 (B7).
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

/-- |v_i| <= ||v|| in the sup norm. -/
theorem abs_coord_le (v : E) (i : Fin p) : |v i| ≤ ‖v‖ := by
  simpa [Real.norm_eq_abs] using norm_le_pi_norm v i

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- B3'(b) under property (P3): T (C_T - C-tilde_T) -> 0, coordinate by coordinate. The
hypotheses are those of Proposition A.1(b) of the full document: the coordinates of
T (H_T(betahat) - H)(betahat - beta_0), T (H_T(beta_0) - H) delta_1 and T R delta_1 delta_1 are
uniformly integrable (each is a finite sum of the entries the document names), sup_T
E(sqrt(T) ||H_T(betahat) - H||) is finite, T times the remainder of (A.4) tends to zero in
probability, and sqrt(T) (E betahat - beta_0) -> 0 (B7). -/
theorem B3_exact_covariance_of_uniformlyIntegrable (A A0 : ℕ → Ω → (E →L[ℝ] E))
    (R : E →L[ℝ] E →L[ℝ] E) (x δ1 : ℕ → Ω → E) (m : ℕ → E) {C : ℝ}
    (hAx : ∀ T, Measurable fun ω => A T ω (x T ω))
    (hAm : ∀ T, Measurable fun ω => A T ω (m T))
    (hA0 : ∀ T, Measurable fun ω => A0 T ω (δ1 T ω))
    (hδ1 : ∀ T, Measurable (δ1 T))
    (hui1 : ∀ i, UniformlyIntegrable P fun (T : ℕ) ω => (T : ℝ) * A T ω (x T ω) i)
    (hui2 : ∀ i, UniformlyIntegrable P fun (T : ℕ) ω => (T : ℝ) * A0 T ω (δ1 T ω) i)
    (hui3 : ∀ i, UniformlyIntegrable P fun (T : ℕ) ω => (T : ℝ) * R (δ1 T ω) (δ1 T ω) i)
    (hmomA : ∀ T : ℕ, Integrable (fun ω => Real.sqrt T * ‖A T ω‖) P ∧
      ∫ ω, Real.sqrt T * ‖A T ω‖ ∂P ≤ C)
    (hrem : TendstoInMeasure P (fun (T : ℕ) ω => (T : ℝ) *
      ‖A T ω (x T ω) - A0 T ω (δ1 T ω) - R (δ1 T ω) (δ1 T ω)‖) atTop 0)
    (hm : Tendsto (fun T : ℕ => Real.sqrt T * ‖m T‖) atTop (𝓝 0)) (i : Fin p) :
    Tendsto (fun T : ℕ => (T : ℝ) * ((∫ ω, A T ω (x T ω - m T) ∂P) i
      - (∫ ω, (A0 T ω (δ1 T ω) + R (δ1 T ω) (δ1 T ω)) ∂P) i)) atTop (𝓝 0) := by
  have hT2 : ∀ T : ℕ, (T : ℝ) = Real.sqrt T * Real.sqrt T := fun T =>
    (Real.mul_self_sqrt (Nat.cast_nonneg T)).symm
  have hRmeas : ∀ T, Measurable fun ω => R (δ1 T ω) (δ1 T ω) := fun T =>
    (R.continuous₂.measurable.comp ((hδ1 T).prodMk (hδ1 T)))
  -- The difference W_T = T (A x - A0 delta_1 - R delta_1 delta_1)_i is uniformly integrable
  -- and tends to zero in probability, so E W_T -> 0.
  set W : ℕ → Ω → ℝ := fun T ω => (T : ℝ) * A T ω (x T ω) i - (T : ℝ) * A0 T ω (δ1 T ω) i
    - (T : ℝ) * R (δ1 T ω) (δ1 T ω) i
  have hWmeas : ∀ T, Measurable (W T) := fun T =>
    ((measurable_const.mul ((measurable_pi_apply i).comp (hAx T))).sub
      (measurable_const.mul ((measurable_pi_apply i).comp (hA0 T)))).sub
      (measurable_const.mul ((measurable_pi_apply i).comp (hRmeas T)))
  have hWui : UniformlyIntegrable P W :=
    uniformlyIntegrable_sub (uniformlyIntegrable_sub (hui1 i) (hui2 i)) (hui3 i)
  have hWconv : TendstoInMeasure P W atTop 0 := by
    rw [tendstoInMeasure_iff_measureReal_norm] at hrem ⊢
    intro ε hε
    refine squeeze_zero (fun T => measureReal_nonneg) (fun T => measureReal_mono ?_) (hrem ε hε)
    intro ω hω
    simp only [Pi.zero_apply, sub_zero, Real.norm_eq_abs, Set.mem_ofPred_eq, W] at hω ⊢
    refine hω.trans ?_
    have hcoord : (T : ℝ) * A T ω (x T ω) i - (T : ℝ) * A0 T ω (δ1 T ω) i
        - (T : ℝ) * R (δ1 T ω) (δ1 T ω) i
        = (T : ℝ) * (A T ω (x T ω) - A0 T ω (δ1 T ω) - R (δ1 T ω) (δ1 T ω)) i := by
      simp only [Pi.sub_apply]; ring
    rw [hcoord, abs_mul, abs_of_nonneg (Nat.cast_nonneg T),
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg T) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_left (abs_coord_le _ i) (Nat.cast_nonneg T)
  have hlimW := tendsto_integral_of_uniformlyIntegrable hWmeas hWui hWconv
  -- For T >= 1 the coordinates, and so the vectors, are integrable.
  have hcoord_int : ∀ (F : ℕ → Ω → E), (∀ T, Measurable (F T)) →
      (∀ j, UniformlyIntegrable P fun (T : ℕ) ω => (T : ℝ) * F T ω j) →
      ∀ T : ℕ, 1 ≤ T → Integrable (F T) P := fun F hF hui T hT => by
    have hT0 : (T : ℝ) ≠ 0 := by positivity
    refine integrable_pi_iff.mpr fun j => (((hui j).1 T).const_mul (T : ℝ)⁻¹).congr
      (Eventually.of_forall fun ω => ?_)
    simp only
    field_simp
  have hAx_int := hcoord_int _ hAx hui1
  have hA0_int := hcoord_int _ hA0 hui2
  have hR_int := hcoord_int _ hRmeas hui3
  have hscale : ∀ T : ℕ, 1 ≤ T → ∀ y : ℝ, 0 ≤ y → y ≤ Real.sqrt T * y := fun T hT y hy => by
    have : 1 ≤ Real.sqrt T := by rw [Real.one_le_sqrt]; exact_mod_cast hT
    nlinarith
  have hAm_int : ∀ T : ℕ, 1 ≤ T → Integrable (fun ω => A T ω (m T)) P :=
    fun T hT => ((hmomA T).1.mul_const ‖m T‖).mono' (hAm T).aestronglyMeasurable
      (Eventually.of_forall fun ω => ((A T ω).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hscale T hT _ (norm_nonneg _)) (norm_nonneg _)))
  -- The covariance correction: T |E[(A m)_i]| <= C sqrt(T) ||m|| -> 0.
  have hcorr : Tendsto (fun T : ℕ => (T : ℝ) * (∫ ω, A T ω (m T) ∂P) i) atTop (𝓝 0) := by
    have hlim : Tendsto (fun T : ℕ => C * (Real.sqrt T * ‖m T‖)) atTop (𝓝 0) := by
      simpa using hm.const_mul C
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [eventually_ge_atTop 1] with T hT
    have hcoord : ‖(T : ℝ) * (∫ ω, A T ω (m T) ∂P) i‖ ≤ (T : ℝ) * ‖∫ ω, A T ω (m T) ∂P‖ := by
      rw [norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg T)]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm _ i) (Nat.cast_nonneg T)
    have hpt : ∀ ω, (T : ℝ) * ‖A T ω (m T)‖ ≤ Real.sqrt T * ‖A T ω‖ * (Real.sqrt T * ‖m T‖) :=
      fun ω => by
        have := mul_le_mul_of_nonneg_left ((A T ω).le_opNorm (m T)) (Nat.cast_nonneg (α := ℝ) T)
        refine this.trans (le_of_eq ?_)
        linear_combination (‖A T ω‖ * ‖m T‖) * hT2 T
    calc ‖(T : ℝ) * (∫ ω, A T ω (m T) ∂P) i‖ ≤ (T : ℝ) * ‖∫ ω, A T ω (m T) ∂P‖ := hcoord
      _ ≤ (T : ℝ) * ∫ ω, ‖A T ω (m T)‖ ∂P :=
          mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (Nat.cast_nonneg T)
      _ = ∫ ω, (T : ℝ) * ‖A T ω (m T)‖ ∂P := (integral_const_mul _ _).symm
      _ ≤ ∫ ω, Real.sqrt T * ‖A T ω‖ * (Real.sqrt T * ‖m T‖) ∂P :=
          integral_mono_of_nonneg (Eventually.of_forall fun ω => by positivity)
            ((hmomA T).1.mul_const _) (Eventually.of_forall hpt)
      _ = (∫ ω, Real.sqrt T * ‖A T ω‖ ∂P) * (Real.sqrt T * ‖m T‖) := integral_mul_const _ _
      _ ≤ C * (Real.sqrt T * ‖m T‖) :=
          mul_le_mul_of_nonneg_right (hmomA T).2 (by positivity)
  -- Assemble: for T >= 1, T ((E[A (x - m)])_i - (E Lead)_i) = E W_T - T (E[A m])_i.
  have hlim := hlimW.sub hcorr
  rw [sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with T hT1
  have hAxi := hAx_int T hT1
  have hLi : Integrable (fun ω => A0 T ω (δ1 T ω) + R (δ1 T ω) (δ1 T ω)) P :=
    (hA0_int T hT1).add (hR_int T hT1)
  have hW_eq : ∫ ω, W T ω ∂P = (T : ℝ) * ((∫ ω, A T ω (x T ω) ∂P) i
      - (∫ ω, (A0 T ω (δ1 T ω) + R (δ1 T ω) (δ1 T ω)) ∂P) i) := by
    have hfun : (fun ω => W T ω) = fun ω => (T : ℝ) * (A T ω (x T ω) i
        - (A0 T ω (δ1 T ω) + R (δ1 T ω) (δ1 T ω)) i) := by
      ext ω; simp only [W, Pi.add_apply]; ring
    rw [hfun, integral_const_mul, integral_sub (integrable_pi_iff.mp hAxi i)
      (integrable_pi_iff.mp hLi i), eval_integral (integrable_pi_iff.mp hAxi) i,
      eval_integral (integrable_pi_iff.mp hLi) i]
  have hsplit : ∫ ω, A T ω (x T ω - m T) ∂P = (∫ ω, A T ω (x T ω) ∂P) - ∫ ω, A T ω (m T) ∂P := by
    simp_rw [map_sub]
    exact integral_sub hAxi (hAm_int T hT1)
  rw [hW_eq, hsplit, Pi.sub_apply]
  ring

omit [IsProbabilityMeasure P] in
/-- The coordinate i of T times a vector bounded by y z, with T = sqrt(T) sqrt(T). -/
theorem abs_scaled_coord_le (T : ℕ) (v : E) (i : Fin p) {y z : ℝ}
    (h : Real.sqrt T * Real.sqrt T * ‖v‖ ≤ y * z) : |(T : ℝ) * v i| ≤ y * z := by
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg T), ← Real.mul_self_sqrt (Nat.cast_nonneg T)]
  exact (mul_le_mul_of_nonneg_left (abs_coord_le v i) (by positivity)).trans h

/-- Sufficient condition for uniform integrability of a product: if |W_T| <= y_T z_T with
y, z >= 0 and sup_T E y_T^q, sup_T E z_T^q finite for some q > 2, then W is uniformly
integrable, because |W|^(q/2) <= (y^q + z^q)/2 (Hoelder's inequality in the form used by the
full document, with q/2 > 1). -/
theorem uniformlyIntegrable_of_le_mul {Wf y z : ℕ → Ω → ℝ} (hW : ∀ T, Measurable (Wf T))
    (hy0 : ∀ T ω, 0 ≤ y T ω) (hz0 : ∀ T ω, 0 ≤ z T ω) {q Cy Cz : ℝ} (hq : 2 < q)
    (hle : ∀ T ω, |Wf T ω| ≤ y T ω * z T ω)
    (hy : ∀ T, Integrable (fun ω => y T ω ^ q) P ∧ ∫ ω, y T ω ^ q ∂P ≤ Cy)
    (hz : ∀ T, Integrable (fun ω => z T ω ^ q) P ∧ ∫ ω, z T ω ^ q ∂P ≤ Cz) :
    UniformlyIntegrable P Wf := by
  have hpt : ∀ T ω, |Wf T ω| ^ (q / 2) ≤ (y T ω ^ q + z T ω ^ q) / 2 := fun T ω => by
    have h := mul_rpow_le_half_sum (y T ω) (z T ω) (q / 2) (hy0 T ω) (hz0 T ω)
    rw [show 2 * (q / 2) = q by ring] at h
    exact (Real.rpow_le_rpow (abs_nonneg _) (hle T ω) (by linarith)).trans h
  have hb : ∀ T, Integrable (fun ω => (y T ω ^ q + z T ω ^ q) / 2) P :=
    fun T => ((hy T).1.add (hz T).1).div_const 2
  refine uniformlyIntegrable_of_moment (r := q / 2) (C := (Cy + Cz) / 2) hW (by linarith)
    (fun T => (integrable_of_nonneg_le ((continuous_abs.measurable.comp (hW T)).pow_const _)
      (hb T) (fun ω => Real.rpow_nonneg (abs_nonneg _) _) (hpt T)).1) fun T => ?_
  refine (integrable_of_nonneg_le ((continuous_abs.measurable.comp (hW T)).pow_const _) (hb T)
    (fun ω => Real.rpow_nonneg (abs_nonneg _) _) (hpt T)).2.trans ?_
  rw [integral_div, integral_add (hy T).1 (hz T).1]
  linarith [(hy T).2, (hz T).2]

/-- B3'(b) under the sufficient conditions: T (C_T - C-tilde_T) -> 0, coordinate by
coordinate, when sup_T E(sqrt(T) ||.||)^q is bounded for ||A||, ||x||, ||A0|| and ||delta_1||
with q > 2 and T^(3/2) times the remainder of (A.4) is O_p(1) (B3'(a)). -/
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
  -- The scaled O_p(1) quantities, with their moments of order q.
  set a : ℕ → Ω → ℝ := fun T ω => Real.sqrt T * ‖A T ω‖
  set u : ℕ → Ω → ℝ := fun T ω => Real.sqrt T * ‖x T ω‖
  set g0 : ℕ → Ω → ℝ := fun T ω => Real.sqrt T * ‖A0 T ω‖
  set d : ℕ → Ω → ℝ := fun T ω => Real.sqrt T * ‖δ1 T ω‖
  have ha0 : ∀ T ω, 0 ≤ a T ω := fun T ω => by positivity
  have hu0 : ∀ T ω, 0 ≤ u T ω := fun T ω => by positivity
  have hg00 : ∀ T ω, 0 ≤ g0 T ω := fun T ω => by positivity
  have hd0 : ∀ T ω, 0 ≤ d T ω := fun T ω => by positivity
  have hRmeas : ∀ T, Measurable fun ω => R (δ1 T ω) (δ1 T ω) := fun T =>
    (R.continuous₂.measurable.comp ((hδ1 T).prodMk (hδ1 T)))
  -- ||R|| d has moment ||R||^q C.
  have hRd : ∀ T, Integrable (fun ω => (‖R‖ * d T ω) ^ q) P ∧
      ∫ ω, (‖R‖ * d T ω) ^ q ∂P ≤ ‖R‖ ^ q * C := fun T => by
    have hfun : (fun ω => (‖R‖ * d T ω) ^ q) = fun ω => ‖R‖ ^ q * d T ω ^ q := by
      ext ω; exact Real.mul_rpow (norm_nonneg R) (hd0 T ω)
    rw [hfun, integral_const_mul]
    exact ⟨(hmomδ T).1.const_mul _, mul_le_mul_of_nonneg_left (hmomδ T).2 (by positivity)⟩
  -- (P3) from the moments: each coordinate is bounded by a product of two of the quantities.
  have hui1 : ∀ i, UniformlyIntegrable P fun (T : ℕ) ω => (T : ℝ) * A T ω (x T ω) i := fun i =>
    uniformlyIntegrable_of_le_mul (fun T => measurable_const.mul
      ((measurable_pi_apply i).comp (hAx T))) ha0 hu0 hq (fun T ω => abs_scaled_coord_le T _ i
        (by have := (A T ω).le_opNorm (x T ω)
            calc _ ≤ Real.sqrt T * Real.sqrt T * (‖A T ω‖ * ‖x T ω‖) := by gcongr
              _ = a T ω * u T ω := by simp only [a, u]; ring)) hmomA hmomx
  have hui2 : ∀ i, UniformlyIntegrable P fun (T : ℕ) ω => (T : ℝ) * A0 T ω (δ1 T ω) i :=
    fun i => uniformlyIntegrable_of_le_mul (fun T => measurable_const.mul
      ((measurable_pi_apply i).comp (hA0 T))) hg00 hd0 hq (fun T ω => abs_scaled_coord_le T _ i
        (by have := (A0 T ω).le_opNorm (δ1 T ω)
            calc _ ≤ Real.sqrt T * Real.sqrt T * (‖A0 T ω‖ * ‖δ1 T ω‖) := by gcongr
              _ = g0 T ω * d T ω := by simp only [g0, d]; ring)) hmomA0 hmomδ
  have hui3 : ∀ i, UniformlyIntegrable P fun (T : ℕ) ω => (T : ℝ) * R (δ1 T ω) (δ1 T ω) i :=
    fun i => uniformlyIntegrable_of_le_mul (y := fun T ω => ‖R‖ * d T ω)
      (fun T => measurable_const.mul ((measurable_pi_apply i).comp (hRmeas T)))
      (fun T ω => mul_nonneg (norm_nonneg R) (hd0 T ω)) hd0 hq
      (fun T ω => abs_scaled_coord_le T _ i
        (by have := R.le_opNorm₂ (δ1 T ω) (δ1 T ω)
            calc _ ≤ Real.sqrt T * Real.sqrt T * (‖R‖ * ‖δ1 T ω‖ * ‖δ1 T ω‖) := by gcongr
              _ = ‖R‖ * d T ω * d T ω := by simp only [d]; ring)) hRd hmomδ
  -- E a_T <= 1 + C, since a <= 1 + a^q.
  have hmomA1 : ∀ T : ℕ, Integrable (fun ω => a T ω) P ∧ ∫ ω, a T ω ∂P ≤ 1 + C := fun T => by
    have hy1 : ∀ ω, a T ω ≤ 1 + a T ω ^ q := fun ω => by
      rcases le_total (a T ω) 1 with h | h
      · linarith [Real.rpow_nonneg (ha0 T ω) q]
      · have : a T ω ^ (1 : ℝ) ≤ a T ω ^ q := Real.rpow_le_rpow_of_exponent_le h (by linarith)
        rw [Real.rpow_one] at this; linarith
    have hb : Integrable (fun ω => 1 + a T ω ^ q) P := (integrable_const 1).add (hmomA T).1
    obtain ⟨hi, h⟩ := integrable_of_nonneg_le (measurable_const.mul (hnA T)) hb (ha0 T) hy1
    rw [integral_add (integrable_const 1) (hmomA T).1] at h
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at h
    have hA2 : ∫ ω, a T ω ^ q ∂P ≤ C := (hmomA T).2
    have h' : ∫ ω, a T ω ∂P ≤ 1 + ∫ ω, a T ω ^ q ∂P := h
    exact ⟨hi, by linarith⟩
  -- T times the remainder tends to zero in probability, since T^(3/2) times it is O_p(1).
  have hrem' : TendstoInMeasure P (fun (T : ℕ) ω => (T : ℝ) *
      ‖A T ω (x T ω) - A0 T ω (δ1 T ω) - R (δ1 T ω) (δ1 T ω)‖) atTop 0 := by
    rw [tendstoInMeasure_iff_measureReal_norm]
    intro ε hε
    have h := tendsto_prob_ge_of_scaled_bounded (fun T => Real.sqrt T) tendsto_sqrt_nat
      (Z := fun T ω => (T : ℝ) * ‖A T ω (x T ω) - A0 T ω (δ1 T ω) - R (δ1 T ω) (δ1 T ω)‖)
      (by refine boundedInProbability_mono (fun T ω => le_of_eq ?_) hrem; ring) hε
    refine h.congr fun T => ?_
    congr 1; ext ω
    simp only [Pi.zero_apply, sub_zero, Real.norm_eq_abs, Set.mem_ofPred_eq]
    rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg T) (norm_nonneg _))]
  exact B3_exact_covariance_of_uniformlyIntegrable A A0 R x δ1 m hAx hAm hA0 hδ1 hui1 hui2 hui3
    hmomA1 hrem' hm i

end Bias
