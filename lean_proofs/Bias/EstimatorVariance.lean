import Bias.StochasticOrder

/-!
Item B7 of docs/new_theory_for_validation.md (Proposition B.1): Var(betahat) = Sigma + o(T^-1).

How the note's objects appear here, for each sample length T:
- `U T` is sqrt(T) (betahat_T - beta_0) and `D T` is sqrt(T) delta_1 = -H^{-1} sqrt(T) s_T(beta_0),
  random vectors in R^p with the sup norm.
- The hypotheses are the note's: sup_T E||U_T||^q and sup_T E||D_T||^q finite for some q > 2
  (q = 2 + epsilon), U_T - D_T -> 0 in probability (from the expansion (1.1)), and E D_T = 0.
  `moment_of_linear_bound` turns the note's bound on sqrt(T) s_T(beta_0) into the bound on D_T.
- The conclusion T (Var(betahat_T) - Sigma_T) -> 0 is stated entrywise as
  E[U_a U_b] - E[U_a] E[U_b] - E[D_a D_b] -> 0, since T Cov(betahat_a, betahat_b) is the first
  two terms and T Sigma_ab = E[D_a D_b].

The proof is the note's: the differences U_a U_b - D_a D_b and U_a - D_a tend to zero in
probability and have a bounded moment of order above one, so their expectations tend to zero
(`tendsto_integral_of_tendstoInMeasure`, the uniform-integrability step). The condition q > 2
is where this bites: the products U_a U_b only have a moment of order q/2, and the step needs
an order above one. The mean part (`B7_mean_tendsto_zero`) is needed because the variance
subtracts E[U_a] E[U_b], which must vanish in the limit.
-/

open MeasureTheory Filter Topology

namespace Bias

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ}

omit [IsProbabilityMeasure P] in
/-- The absolute value of a measurable real function is measurable. -/
theorem measurable_abs_comp {f : Ω → ℝ} (hf : Measurable f) : Measurable fun ω => |f ω| :=
  continuous_abs.measurable.comp hf

omit [IsProbabilityMeasure P] in
/-- If ||D_T|| <= c ||S_T|| with c >= 0 fixed and sup_T E||S_T||^q <= C, then
sup_T E||D_T||^q <= c^q C. With D_T = -H^{-1} sqrt(T) s_T(beta_0) and c the operator norm of
H^{-1}, this is the note's route from the moment of the score to the moment of delta_1. -/
theorem moment_of_linear_bound (D S : ℕ → Ω → Fin p → ℝ) (hD : ∀ T, Measurable (D T))
    {c q C : ℝ} (hc : 0 ≤ c) (hq : 0 ≤ q) (hDS : ∀ T ω, ‖D T ω‖ ≤ c * ‖S T ω‖)
    (hSint : ∀ T, Integrable (fun ω => ‖S T ω‖ ^ q) P) (hSC : ∀ T, ∫ ω, ‖S T ω‖ ^ q ∂P ≤ C) :
    ∀ T, Integrable (fun ω => ‖D T ω‖ ^ q) P ∧ ∫ ω, ‖D T ω‖ ^ q ∂P ≤ c ^ q * C := by
  intro T
  -- ||D||^q <= (c ||S||)^q = c^q ||S||^q.
  obtain ⟨hint, hle⟩ := integrable_of_nonneg_le ((hD T).norm.pow_const q)
    ((hSint T).const_mul (c ^ q)) (fun ω => Real.rpow_nonneg (norm_nonneg _) q) fun ω => by
      rw [← Real.mul_rpow hc (norm_nonneg _)]
      exact Real.rpow_le_rpow (norm_nonneg _) (hDS T ω) hq
  refine ⟨hint, hle.trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hSC T) (Real.rpow_nonneg hc q)

variable (U D : ℕ → Ω → Fin p → ℝ) (hU : ∀ T, Measurable (U T)) (hD : ∀ T, Measurable (D T))
  {q C : ℝ} (hq : 2 < q)
  (hUint : ∀ T, Integrable (fun ω => ‖U T ω‖ ^ q) P) (hUC : ∀ T, ∫ ω, ‖U T ω‖ ^ q ∂P ≤ C)
  (hDint : ∀ T, Integrable (fun ω => ‖D T ω‖ ^ q) P) (hDC : ∀ T, ∫ ω, ‖D T ω‖ ^ q ∂P ≤ C)
  (hconv : TendstoInMeasure P (fun T ω => U T ω - D T ω) atTop 0)
  (hD0 : ∀ T a, ∫ ω, D T ω a ∂P = 0)

omit [IsProbabilityMeasure P] in
/-- A coordinate of a random vector is measurable. -/
theorem measurable_coord {V : ℕ → Ω → Fin p → ℝ} (hV : ∀ T, Measurable (V T)) (T : ℕ)
    (a : Fin p) : Measurable fun ω => V T ω a :=
  (measurable_pi_apply a).comp (hV T)

/-- |v_a|^q <= ||v||^q in the sup norm. -/
theorem coord_rpow_le (v : Fin p → ℝ) (a : Fin p) {q : ℝ} (hq : 0 ≤ q) :
    |v a| ^ q ≤ ‖v‖ ^ q :=
  Real.rpow_le_rpow (abs_nonneg _) (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v a) hq

omit [IsProbabilityMeasure P] in
/-- A moment bound on ||V|| bounds the same moment of each coordinate, |V_a| <= ||V||. -/
theorem coord_moment {V : ℕ → Ω → Fin p → ℝ} (hV : ∀ T, Measurable (V T)) {q C : ℝ}
    (hq : 0 ≤ q) (hint : ∀ T, Integrable (fun ω => ‖V T ω‖ ^ q) P)
    (hC : ∀ T, ∫ ω, ‖V T ω‖ ^ q ∂P ≤ C) (T : ℕ) (a : Fin p) :
    Integrable (fun ω => |V T ω a| ^ q) P ∧ ∫ ω, |V T ω a| ^ q ∂P ≤ C := by
  obtain ⟨hi, hle⟩ := integrable_of_nonneg_le
    ((measurable_abs_comp (measurable_coord hV T a)).pow_const q) (hint T)
    (fun ω => Real.rpow_nonneg (abs_nonneg _) q) fun ω => coord_rpow_le (V T ω) a hq
  exact ⟨hi, hle.trans (hC T)⟩

omit [IsProbabilityMeasure P] in
/-- Convergence in probability of a random vector implies that of each coordinate. -/
theorem coord_tendstoInMeasure {V : ℕ → Ω → Fin p → ℝ} [IsFiniteMeasure P]
    (hV : TendstoInMeasure P V atTop 0) (a : Fin p) :
    TendstoInMeasure P (fun T ω => V T ω a) atTop 0 := by
  rw [tendstoInMeasure_iff_measureReal_norm] at hV ⊢
  intro ε hε
  refine squeeze_zero (fun T => measureReal_nonneg) (fun T => measureReal_mono ?_) (hV ε hε)
  intro ω hω
  simp only [Pi.zero_apply, sub_zero, Set.mem_ofPred_eq] at hω ⊢
  exact hω.trans (norm_le_pi_norm (V T ω) a)

omit [IsProbabilityMeasure P] in
include hUint hUC hDint hDC in
/-- The common dominating function of both parts of B7, G_T = 2^r (||U_T||^q + ||D_T||^q):
integrable, with E G_T <= 2^r (C + C). -/
theorem dominating_moment (r : ℝ) (T : ℕ) :
    Integrable (fun ω => 2 ^ r * (‖U T ω‖ ^ q + ‖D T ω‖ ^ q)) P ∧
    ∫ ω, 2 ^ r * (‖U T ω‖ ^ q + ‖D T ω‖ ^ q) ∂P ≤ 2 ^ r * (C + C) := by
  refine ⟨((hUint T).add (hDint T)).const_mul _, ?_⟩
  rw [integral_const_mul, integral_add (hUint T) (hDint T)]
  exact mul_le_mul_of_nonneg_left (add_le_add (hUC T) (hDC T)) (by positivity)

include hU hD hq hUint hUC hDint hDC hconv hD0 in
/-- B7, mean: sqrt(T) (E betahat_T - beta_0) -> 0, coordinate by coordinate. -/
theorem B7_mean_tendsto_zero (a : Fin p) :
    Tendsto (fun T => ∫ ω, U T ω a ∂P) atTop (𝓝 0) := by
  have hq0 : 0 ≤ q := by linarith
  -- W_T = U_a - D_a -> 0 in probability, and |W_T|^q <= 2^q (||U||^q + ||D||^q).
  have hWconv : TendstoInMeasure P (fun T ω => U T ω a - D T ω a) atTop 0 :=
    coord_tendstoInMeasure (V := fun T ω => U T ω - D T ω) hconv a
  have hWmeas : ∀ T, Measurable fun ω => U T ω a - D T ω a :=
    fun T => (measurable_coord hU T a).sub (measurable_coord hD T a)
  have hW := fun T => integrable_of_nonneg_le ((measurable_abs_comp (hWmeas T)).pow_const q)
    (dominating_moment U D hUint hUC hDint hDC q T).1
    (fun ω => Real.rpow_nonneg (abs_nonneg _) q) fun ω =>
      (Real.rpow_le_rpow (abs_nonneg _) (abs_sub _ _) hq0).trans
        ((rpow_add_le_two_rpow _ _ q (abs_nonneg _) (abs_nonneg _) hq0).trans
          (mul_le_mul_of_nonneg_left
            (add_le_add (coord_rpow_le (U T ω) a hq0) (coord_rpow_le (D T ω) a hq0))
            (by positivity)))
  have hlim := tendsto_integral_of_tendstoInMeasure hWmeas hWconv (by linarith)
    (fun T => (hW T).1) fun T => (hW T).2.trans (dominating_moment U D hUint hUC hDint hDC q T).2
  -- E U_a = E(U_a - D_a) + E D_a and E D_a = 0.
  refine hlim.congr fun T => ?_
  have hUi := integrable_of_rpow_moment (measurable_coord hU T a) (by linarith)
    (coord_moment hU hq0 hUint hUC T a).1
  have hDi := integrable_of_rpow_moment (measurable_coord hD T a) (by linarith)
    (coord_moment hD hq0 hDint hDC T a).1
  rw [integral_sub hUi hDi, hD0 T a, sub_zero]

/-- (x^2)^(q/2) = x^q for x >= 0. -/
theorem sq_rpow_half (x q : ℝ) (hx : 0 ≤ x) : (x ^ 2) ^ (q / 2) = x ^ q := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  congr 1
  push_cast
  ring

omit [IsProbabilityMeasure P] in
/-- |V_a V_b|^(q/2) <= ||V||^q, which makes V_a V_b integrable when E||V||^q is finite. -/
theorem coord_product_moment {V : ℕ → Ω → Fin p → ℝ} (hV : ∀ T, Measurable (V T)) {q : ℝ}
    (hq : 0 ≤ q) (hint : ∀ T, Integrable (fun ω => ‖V T ω‖ ^ q) P) (T : ℕ) (a b : Fin p) :
    (∀ ω, |V T ω a * V T ω b| ^ (q / 2) ≤ ‖V T ω‖ ^ q) ∧
    Integrable (fun ω => |V T ω a * V T ω b| ^ (q / 2)) P := by
  -- |V_a V_b| <= ||V||^2, and (||V||^2)^(q/2) = ||V||^q.
  have hpt : ∀ ω, |V T ω a * V T ω b| ^ (q / 2) ≤ ‖V T ω‖ ^ q := fun ω => by
    have ha : |V T ω a| ≤ ‖V T ω‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm (V T ω) a
    have hb : |V T ω b| ≤ ‖V T ω‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm (V T ω) b
    have hab : |V T ω a * V T ω b| ≤ ‖V T ω‖ ^ 2 := by
      rw [abs_mul, sq]; exact mul_le_mul ha hb (abs_nonneg _) (norm_nonneg _)
    rw [← sq_rpow_half (‖V T ω‖) q (norm_nonneg _)]
    exact Real.rpow_le_rpow (abs_nonneg _) hab (by linarith)
  exact ⟨hpt, (integrable_of_nonneg_le
    ((measurable_abs_comp ((measurable_coord hV T a).mul (measurable_coord hV T b))).pow_const _)
    (hint T) (fun ω => Real.rpow_nonneg (abs_nonneg _) _) hpt).1⟩

include hU hD hq hUint hUC hDint hDC hconv hD0 in
/-- B7, eq. (3.9): T (Var(betahat_T) - Sigma_T) -> 0 entrywise, written as
E[U_a U_b] - E[U_a] E[U_b] - E[D_a D_b] -> 0. -/
theorem B7_variance (a b : Fin p) :
    Tendsto (fun T => (∫ ω, U T ω a * U T ω b ∂P - (∫ ω, U T ω a ∂P) * ∫ ω, U T ω b ∂P)
      - ∫ ω, D T ω a * D T ω b ∂P) atTop (𝓝 0) := by
  have hq0 : 0 ≤ q := by linarith
  have hq1 : 1 < q / 2 := by linarith
  -- W_T = U_a U_b - D_a D_b = (U_a - D_a) U_b + (U_b - D_b) D_a -> 0 in probability, because
  -- each difference -> 0 and |U_b|, |D_a| are O_p(1) by Markov.
  have hbounded : ∀ (V : ℕ → Ω → Fin p → ℝ), (∀ T, Measurable (V T)) →
      (∀ T, Integrable (fun ω => ‖V T ω‖ ^ q) P) → (∀ T, ∫ ω, ‖V T ω‖ ^ q ∂P ≤ C) →
      ∀ c, BoundedInProbability P fun T ω => |V T ω c| := by
    intro V hV hint hC c
    exact boundedInProbability_of_moment _ (fun T ω => abs_nonneg _) (by linarith)
      (fun T => (coord_moment hV hq0 hint hC T c).1) (fun T => (coord_moment hV hq0 hint hC T c).2)
  have hda := coord_tendstoInMeasure (V := fun T ω => U T ω - D T ω) hconv a
  have hdb := coord_tendstoInMeasure (V := fun T ω => U T ω - D T ω) hconv b
  have hWconv : TendstoInMeasure P (fun T ω => U T ω a * U T ω b - D T ω a * D T ω b) atTop 0 := by
    have h := tendstoInMeasure_add (tendstoInMeasure_mul_bounded hda (hbounded U hU hUint hUC b))
      (tendstoInMeasure_mul_bounded hdb (hbounded D hD hDint hDC a))
    convert h using 3 with T ω
    simp only [Pi.sub_apply]
    ring
  -- Moment of order q/2 > 1: |W|^(q/2) <= 2^(q/2) (||U||^q + ||D||^q).
  have hUp := coord_product_moment hU hq0 hUint
  have hDp := coord_product_moment hD hq0 hDint
  have hWmeas : ∀ T, Measurable fun ω => U T ω a * U T ω b - D T ω a * D T ω b := fun T =>
    ((measurable_coord hU T a).mul (measurable_coord hU T b)).sub
      ((measurable_coord hD T a).mul (measurable_coord hD T b))
  have hW := fun T => integrable_of_nonneg_le ((measurable_abs_comp (hWmeas T)).pow_const (q / 2))
    (dominating_moment U D hUint hUC hDint hDC (q / 2) T).1
    (fun ω => Real.rpow_nonneg (abs_nonneg _) _) fun ω =>
      (Real.rpow_le_rpow (abs_nonneg _) (abs_sub _ _) (by linarith)).trans
        ((rpow_add_le_two_rpow _ _ _ (abs_nonneg _) (abs_nonneg _) (by linarith)).trans
          (mul_le_mul_of_nonneg_left (add_le_add ((hUp T a b).1 ω) ((hDp T a b).1 ω))
            (by positivity)))
  have hlimW := tendsto_integral_of_tendstoInMeasure hWmeas hWconv hq1 (fun T => (hW T).1)
    fun T => (hW T).2.trans (dominating_moment U D hUint hUC hDint hDC (q / 2) T).2
  -- E W_T = E[U_a U_b] - E[D_a D_b], and E[U_a] E[U_b] -> 0 by the mean part.
  have hprod := (B7_mean_tendsto_zero U D hU hD hq hUint hUC hDint hDC hconv hD0 a).mul
    (B7_mean_tendsto_zero U D hU hD hq hUint hUC hDint hDC hconv hD0 b)
  rw [mul_zero] at hprod
  have hlim := hlimW.sub hprod
  rw [sub_zero] at hlim
  refine hlim.congr fun T => ?_
  have hUi : Integrable (fun ω => U T ω a * U T ω b) P := integrable_of_rpow_moment
    ((measurable_coord hU T a).mul (measurable_coord hU T b)) hq1.le (hUp T a b).2
  have hDi : Integrable (fun ω => D T ω a * D T ω b) P := integrable_of_rpow_moment
    ((measurable_coord hD T a).mul (measurable_coord hD T b)) hq1.le (hDp T a b).2
  rw [integral_sub hUi hDi]
  ring

end Bias
