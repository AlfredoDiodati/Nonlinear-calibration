import Bias.StochasticOrder

/-!
Item B7 of docs/new_theory_for_validation.md (Proposition B.1): Var(betahat) = Sigma + o(T^-1).

How the note's objects appear here, for each sample length T:
- `U T` is sqrt(T) (betahat_T - beta_0) and `D T` is sqrt(T) delta_1 = -H^{-1} sqrt(T) s_T(beta_0),
  random vectors in R^p with the sup norm.
- The hypotheses of B7 in the note: U_T - D_T -> 0 in probability (from the expansion (1.1)),
  E D_T = 0, and ||U_T||^2 and ||D_T||^2 uniformly integrable (property (P3a)):
  `B7_mean_tendsto_zero_of_uniformlyIntegrable`, `B7_variance_of_uniformlyIntegrable`.
- The sufficient condition: sup_T E||U_T||^q and sup_T E||D_T||^q finite for some q > 2
  (q = 2 + epsilon), which gives (P3a) by `sq_norm_uniformlyIntegrable_of_moment`:
  `B7_mean_tendsto_zero`, `B7_variance`. `moment_of_linear_bound` turns the note's bound on
  sqrt(T) s_T(beta_0) into the bound on D_T.
- The conclusion T (Var(betahat_T) - Sigma_T) -> 0 is stated entrywise as
  E[U_a U_b] - E[U_a] E[U_b] - E[D_a D_b] -> 0, since T Cov(betahat_a, betahat_b) is the first
  two terms and T Sigma_ab = E[D_a D_b].

The proof is the note's: the differences U_a U_b - D_a D_b and U_a - D_a tend to zero in
probability and are dominated by ||U_T||^2 + ||D_T||^2 and 2 + ||U_T||^2 + ||D_T||^2, so they
are uniformly integrable and their expectations tend to zero by Vitali's theorem
(`tendsto_integral_of_uniformlyIntegrable`). The mean part is needed because the variance
subtracts E[U_a] E[U_b], which must vanish in the limit.
-/

open MeasureTheory Filter Topology

namespace Bias

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {p : ℕ}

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

/-- |v_a| <= 1 + ||v||^2 in the sup norm. -/
theorem coord_le_one_add_sq (v : Fin p → ℝ) (a : Fin p) : |v a| ≤ 1 + ‖v‖ ^ 2 := by
  have h := norm_le_pi_norm v a
  rw [Real.norm_eq_abs] at h
  nlinarith [sq_nonneg (‖v‖ - 1), norm_nonneg v]

/-- |v_a v_b| <= ||v||^2 in the sup norm. -/
theorem coord_mul_le_sq (v : Fin p → ℝ) (a b : Fin p) : |v a * v b| ≤ ‖v‖ ^ 2 := by
  have ha := norm_le_pi_norm v a
  have hb := norm_le_pi_norm v b
  rw [Real.norm_eq_abs] at ha hb
  rw [abs_mul, sq]
  exact mul_le_mul ha hb (abs_nonneg _) (norm_nonneg _)

include hU hD hconv hD0 in
/-- B7, mean, under property (P3a): if ||U_T||^2 and ||D_T||^2 are uniformly integrable, then
sqrt(T) (E betahat_T - beta_0) -> 0, coordinate by coordinate. -/
theorem B7_mean_tendsto_zero_of_uniformlyIntegrable
    (hUui : UniformlyIntegrable P fun T ω => ‖U T ω‖ ^ 2)
    (hDui : UniformlyIntegrable P fun T ω => ‖D T ω‖ ^ 2) (a : Fin p) :
    Tendsto (fun T => ∫ ω, U T ω a ∂P) atTop (𝓝 0) := by
  -- W_T = U_a - D_a -> 0 in probability, and |W_T| <= (1 + ||U||^2) + (1 + ||D||^2), which is
  -- uniformly integrable.
  have hU1 := uniformlyIntegrable_add (uniformlyIntegrable_const 1) hUui
  have hD1 := uniformlyIntegrable_add (uniformlyIntegrable_const 1) hDui
  have hWmeas : ∀ T, Measurable fun ω => U T ω a - D T ω a :=
    fun T => (measurable_coord hU T a).sub (measurable_coord hD T a)
  have hW : UniformlyIntegrable P fun T ω => U T ω a - D T ω a :=
    uniformlyIntegrable_of_abs_le (fun T => (hWmeas T).aestronglyMeasurable)
      (uniformlyIntegrable_add hU1 hD1) fun T ω =>
        (abs_sub _ _).trans (add_le_add (coord_le_one_add_sq _ a) (coord_le_one_add_sq _ a))
  have hlim := tendsto_integral_of_uniformlyIntegrable hWmeas hW
    (coord_tendstoInMeasure (V := fun T ω => U T ω - D T ω) hconv a)
  -- E U_a = E(U_a - D_a) + E D_a and E D_a = 0.
  refine hlim.congr fun T => ?_
  have hUi : Integrable (fun ω => U T ω a) P := (hU1.1 T).mono'
    (measurable_coord hU T a).aestronglyMeasurable
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact coord_le_one_add_sq _ a)
  have hDi : Integrable (fun ω => D T ω a) P := (hD1.1 T).mono'
    (measurable_coord hD T a).aestronglyMeasurable
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact coord_le_one_add_sq _ a)
  rw [integral_sub hUi hDi, hD0 T a, sub_zero]

include hU hD hconv hD0 in
/-- B7, eq. (3.9), under property (P3a): if ||U_T||^2 and ||D_T||^2 are uniformly integrable,
then T (Var(betahat_T) - Sigma_T) -> 0 entrywise, written as
E[U_a U_b] - E[U_a] E[U_b] - E[D_a D_b] -> 0. -/
theorem B7_variance_of_uniformlyIntegrable
    (hUui : UniformlyIntegrable P fun T ω => ‖U T ω‖ ^ 2)
    (hDui : UniformlyIntegrable P fun T ω => ‖D T ω‖ ^ 2) (a b : Fin p) :
    Tendsto (fun T => (∫ ω, U T ω a * U T ω b ∂P - (∫ ω, U T ω a ∂P) * ∫ ω, U T ω b ∂P)
      - ∫ ω, D T ω a * D T ω b ∂P) atTop (𝓝 0) := by
  -- |V_c| <= 1 + ||V||^2, which is uniformly integrable, so |V_c| = O_p(1) by Markov.
  have hbounded : ∀ V : ℕ → Ω → Fin p → ℝ, UniformlyIntegrable P (fun T ω => ‖V T ω‖ ^ 2) →
      ∀ c, BoundedInProbability P fun T ω => |V T ω c| := fun V hV c =>
    boundedInProbability_mono (fun T ω => coord_le_one_add_sq (V T ω) c)
      ((uniformlyIntegrable_add (uniformlyIntegrable_const 1) hV).boundedInProbability
        fun T ω => by positivity)
  -- W_T = U_a U_b - D_a D_b = (U_a - D_a) U_b + (U_b - D_b) D_a -> 0 in probability.
  have hda := coord_tendstoInMeasure (V := fun T ω => U T ω - D T ω) hconv a
  have hdb := coord_tendstoInMeasure (V := fun T ω => U T ω - D T ω) hconv b
  have hWconv : TendstoInMeasure P (fun T ω => U T ω a * U T ω b - D T ω a * D T ω b) atTop 0 := by
    have h := tendstoInMeasure_add (tendstoInMeasure_mul_bounded hda (hbounded U hUui b))
      (tendstoInMeasure_mul_bounded hdb (hbounded D hDui a))
    convert h using 3 with T ω
    simp only [Pi.sub_apply]
    ring
  -- |W_T| <= ||U||^2 + ||D||^2, which is uniformly integrable.
  have hWmeas : ∀ T, Measurable fun ω => U T ω a * U T ω b - D T ω a * D T ω b := fun T =>
    ((measurable_coord hU T a).mul (measurable_coord hU T b)).sub
      ((measurable_coord hD T a).mul (measurable_coord hD T b))
  have hW : UniformlyIntegrable P fun T ω => U T ω a * U T ω b - D T ω a * D T ω b :=
    uniformlyIntegrable_of_abs_le (fun T => (hWmeas T).aestronglyMeasurable)
      (uniformlyIntegrable_add hUui hDui) fun T ω =>
        (abs_sub _ _).trans (add_le_add (coord_mul_le_sq _ a b) (coord_mul_le_sq _ a b))
  have hlimW := tendsto_integral_of_uniformlyIntegrable hWmeas hW hWconv
  -- E W_T = E[U_a U_b] - E[D_a D_b], and E[U_a] E[U_b] -> 0 by the mean part.
  have hprod := (B7_mean_tendsto_zero_of_uniformlyIntegrable U D hU hD hconv hD0 hUui hDui a).mul
    (B7_mean_tendsto_zero_of_uniformlyIntegrable U D hU hD hconv hD0 hUui hDui b)
  rw [mul_zero] at hprod
  have hlim := hlimW.sub hprod
  rw [sub_zero] at hlim
  refine hlim.congr fun T => ?_
  have hUi : Integrable (fun ω => U T ω a * U T ω b) P := (hUui.1 T).mono'
    ((measurable_coord hU T a).mul (measurable_coord hU T b)).aestronglyMeasurable
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact coord_mul_le_sq _ a b)
  have hDi : Integrable (fun ω => D T ω a * D T ω b) P := (hDui.1 T).mono'
    ((measurable_coord hD T a).mul (measurable_coord hD T b)).aestronglyMeasurable
    (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact coord_mul_le_sq _ a b)
  rw [integral_sub hUi hDi]
  ring

/-- (x^2)^(q/2) = x^q for x >= 0. -/
theorem sq_rpow_half (x q : ℝ) (hx : 0 ≤ x) : (x ^ 2) ^ (q / 2) = x ^ q := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  congr 1
  push_cast
  ring

/-- Sufficient condition for (P3a) in B7: sup_T E||V_T||^q <= C with q > 2 makes ||V_T||^2
uniformly integrable, since (||V||^2)^(q/2) = ||V||^q and q/2 > 1. -/
theorem sq_norm_uniformlyIntegrable_of_moment {V : ℕ → Ω → Fin p → ℝ}
    (hV : ∀ T, Measurable (V T)) {q C : ℝ} (hq : 2 < q)
    (hint : ∀ T, Integrable (fun ω => ‖V T ω‖ ^ q) P) (hC : ∀ T, ∫ ω, ‖V T ω‖ ^ q ∂P ≤ C) :
    UniformlyIntegrable P fun T ω => ‖V T ω‖ ^ 2 := by
  have hfun : ∀ T, (fun ω => |‖V T ω‖ ^ 2| ^ (q / 2)) = fun ω => ‖V T ω‖ ^ q := fun T => by
    ext ω; rw [abs_of_nonneg (by positivity), sq_rpow_half _ _ (norm_nonneg _)]
  exact uniformlyIntegrable_of_moment (r := q / 2) (fun T => (hV T).norm.pow_const 2) (by linarith)
    (fun T => by rw [hfun T]; exact hint T) fun T => by rw [hfun T]; exact hC T

include hU hD hq hUint hUC hDint hDC hconv hD0 in
/-- B7, mean, under the sufficient condition: sup_T E||U_T||^q and sup_T E||D_T||^q finite for
some q > 2. -/
theorem B7_mean_tendsto_zero (a : Fin p) :
    Tendsto (fun T => ∫ ω, U T ω a ∂P) atTop (𝓝 0) :=
  B7_mean_tendsto_zero_of_uniformlyIntegrable U D hU hD hconv hD0
    (sq_norm_uniformlyIntegrable_of_moment hU hq hUint hUC)
    (sq_norm_uniformlyIntegrable_of_moment hD hq hDint hDC) a

include hU hD hq hUint hUC hDint hDC hconv hD0 in
/-- B7, eq. (3.9), under the sufficient condition: T (Var(betahat_T) - Sigma_T) -> 0
entrywise, written as E[U_a U_b] - E[U_a] E[U_b] - E[D_a D_b] -> 0. -/
theorem B7_variance (a b : Fin p) :
    Tendsto (fun T => (∫ ω, U T ω a * U T ω b ∂P - (∫ ω, U T ω a ∂P) * ∫ ω, U T ω b ∂P)
      - ∫ ω, D T ω a * D T ω b ∂P) atTop (𝓝 0) :=
  B7_variance_of_uniformlyIntegrable U D hU hD hconv hD0
    (sq_norm_uniformlyIntegrable_of_moment hU hq hUint hUC)
    (sq_norm_uniformlyIntegrable_of_moment hD hq hDint hDC) a b

end Bias
