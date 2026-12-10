import Bias.StochasticOrder
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Independence.Integration

/-!
B8 in docs/assumptions_propositions_proofs.md: the plug-in bias estimator from M reference runs
satisfies T (bhat - b_T) = A_{T,M} + B_{T,M}, with A_{T,M} -> 0 in probability uniformly in M
as T -> infinity, and sqrt(M) B_{T,M} = O_p(1) uniformly in T and M, the two parts of (3.11).

Everything is indexed by the sample length T and the number of reference runs M >= 2, on one
probability space; reference run m (m = 0, 1, ...) at length T is the same random variable for
every M, and the estimators at (T, M) use runs 0, ..., M - 1.

- `UniformlyToZero P A` is the first part of (3.11): for every eta, delta > 0, for all large T,
  P(|A_{T,M}| >= eta) <= delta for every M >= 2.
- `UniformlyRootM P B` is the second part of (3.11): for every delta > 0 there is K with
  P(sqrt(M) |B_{T,M}| > K) <= delta for every T and every M >= 2.
- `UniformlyBounded P A` is A_{T,M} = O_p(1) uniformly in M, for large T.
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace Bias

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- First part of (3.11): A_{T,M} -> 0 in probability as T -> infinity, uniformly in M >= 2. -/
def UniformlyToZero (P : Measure Ω) (A : ℕ → ℕ → Ω → ℝ) : Prop :=
  ∀ η > 0, ∀ δ > 0, ∀ᶠ T in atTop, ∀ M : ℕ, 2 ≤ M → P.real {ω | η ≤ |A T M ω|} ≤ δ

/-- Second part of (3.11): sqrt(M) B_{T,M} = O_p(1) uniformly in T and in M >= 2. -/
def UniformlyRootM (P : Measure Ω) (B : ℕ → ℕ → Ω → ℝ) : Prop :=
  ∀ δ > 0, ∃ K : ℝ, ∀ T M : ℕ, 2 ≤ M → P.real {ω | K < Real.sqrt M * |B T M ω|} ≤ δ

/-- A_{T,M} = O_p(1) uniformly in M >= 2, for all large T. -/
def UniformlyBounded (P : Measure Ω) (A : ℕ → ℕ → Ω → ℝ) : Prop :=
  ∀ δ > 0, ∃ K : ℝ, ∀ᶠ T in atTop, ∀ M : ℕ, 2 ≤ M → P.real {ω | K < |A T M ω|} ≤ δ

theorem one_le_sqrt_of_two_le {M : ℕ} (hM : 2 ≤ M) : 1 ≤ Real.sqrt M := by
  rw [Real.one_le_sqrt]; exact_mod_cast (by omega : 1 ≤ M)

/-- Union bound for two events, in the form used throughout this file. -/
theorem measureReal_le_of_subset_union {s t u : Set Ω} (h : s ⊆ t ∪ u) {a b : ℝ}
    (ht : P.real t ≤ a) (hu : P.real u ≤ b) : P.real s ≤ a + b :=
  (measureReal_mono h).trans ((measureReal_union_le t u).trans (add_le_add ht hu))

theorem uniformlyRootM_add {B1 B2 : ℕ → ℕ → Ω → ℝ} (h1 : UniformlyRootM P B1)
    (h2 : UniformlyRootM P B2) : UniformlyRootM P fun T M ω => B1 T M ω + B2 T M ω := by
  intro δ hδ
  obtain ⟨K1, hK1⟩ := h1 (δ / 2) (by linarith)
  obtain ⟨K2, hK2⟩ := h2 (δ / 2) (by linarith)
  refine ⟨K1 + K2, fun T M hM => ?_⟩
  have hsub : {ω | K1 + K2 < Real.sqrt M * |B1 T M ω + B2 T M ω|}
      ⊆ {ω | K1 < Real.sqrt M * |B1 T M ω|} ∪ {ω | K2 < Real.sqrt M * |B2 T M ω|} := by
    intro ω hω
    by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hc hω
    have := mul_le_mul_of_nonneg_left (abs_add_le (B1 T M ω) (B2 T M ω)) (Real.sqrt_nonneg M)
    linarith
  have := measureReal_le_of_subset_union hsub (hK1 T M hM) (hK2 T M hM)
  linarith

theorem uniformlyRootM_const_mul {B : ℕ → ℕ → Ω → ℝ} (c : ℝ) (h : UniformlyRootM P B) :
    UniformlyRootM P fun T M ω => c * B T M ω := by
  intro δ hδ
  obtain ⟨K, hK⟩ := h δ hδ
  refine ⟨|c| * max K 0, fun T M hM => (measureReal_mono fun ω hω => ?_).trans (hK T M hM)⟩
  simp only [Set.mem_ofPred_eq] at hω ⊢
  by_contra hc
  push Not at hc
  rw [abs_mul] at hω
  have : Real.sqrt M * (|c| * |B T M ω|) ≤ |c| * max K 0 := by
    calc Real.sqrt M * (|c| * |B T M ω|) = |c| * (Real.sqrt M * |B T M ω|) := by ring
      _ ≤ |c| * max K 0 := mul_le_mul_of_nonneg_left (hc.trans (le_max_left K 0)) (abs_nonneg c)
  linarith

theorem uniformlyRootM_sum {ι : Type*} (s : Finset ι) {B : ι → ℕ → ℕ → Ω → ℝ}
    (h : ∀ i ∈ s, UniformlyRootM P (B i)) :
    UniformlyRootM P fun T M ω => ∑ i ∈ s, B i T M ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro δ hδ
    exact ⟨0, fun T M _ => by simp [hδ.le]⟩
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact uniformlyRootM_add (h j (Finset.mem_insert_self j s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- Chebyshev: if E[M B_{T,M}^2] <= C for all T and M >= 2, then sqrt(M) B = O_p(1) uniformly. -/
theorem uniformlyRootM_of_sq_moment {B : ℕ → ℕ → Ω → ℝ} {C : ℝ}
    (hint : ∀ T M : ℕ, 2 ≤ M → Integrable (fun ω => (M : ℝ) * B T M ω ^ 2) P)
    (hC : ∀ T M : ℕ, 2 ≤ M → ∫ ω, (M : ℝ) * B T M ω ^ 2 ∂P ≤ C) : UniformlyRootM P B := by
  intro δ hδ
  -- Markov for the square, as in `boundedInProbability_of_moment` with q = 2.
  set K2 := |C| / δ + 1 with hK2
  have hK2pos : 0 < K2 := by positivity
  refine ⟨Real.sqrt K2, fun T M hM => ?_⟩
  have hsub : {ω | Real.sqrt K2 < Real.sqrt M * |B T M ω|} ⊆ {ω | K2 ≤ (M : ℝ) * B T M ω ^ 2} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    -- Square both sides: K2 < (sqrt(M) |B|)^2 = M B^2.
    have h := mul_self_lt_mul_self (Real.sqrt_nonneg K2) hω
    rw [Real.mul_self_sqrt hK2pos.le] at h
    have hsq : Real.sqrt M * |B T M ω| * (Real.sqrt M * |B T M ω|) = (M : ℝ) * B T M ω ^ 2 := by
      calc _ = (Real.sqrt M * Real.sqrt M) * (|B T M ω| * |B T M ω|) := by ring
        _ = (M : ℝ) * B T M ω ^ 2 := by
            rw [Real.mul_self_sqrt (Nat.cast_nonneg M), ← sq, sq_abs]
    linarith
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun ω => by positivity) (hint T M hM) K2
  have h1 : K2 * P.real {ω | K2 ≤ (M : ℝ) * B T M ω ^ 2} ≤ |C| :=
    hmarkov.trans ((hC T M hM).trans (le_abs_self C))
  have h2 : |C| ≤ K2 * δ := by rw [hK2]; field_simp; nlinarith [abs_nonneg C]
  have h3 : P.real {ω | K2 ≤ (M : ℝ) * B T M ω ^ 2} ≤ δ := by
    nlinarith [measureReal_nonneg (μ := P) (s := {ω | K2 ≤ (M : ℝ) * B T M ω ^ 2})]
  exact (measureReal_mono hsub).trans h3

/-- Markov: if E[sqrt(M) |B_{T,M}|] <= C for all T and M >= 2, then sqrt(M) B = O_p(1)
uniformly. -/
theorem uniformlyRootM_of_abs_moment {B : ℕ → ℕ → Ω → ℝ} {C : ℝ}
    (hint : ∀ T M : ℕ, 2 ≤ M → Integrable (fun ω => Real.sqrt M * |B T M ω|) P)
    (hC : ∀ T M : ℕ, 2 ≤ M → ∫ ω, Real.sqrt M * |B T M ω| ∂P ≤ C) : UniformlyRootM P B := by
  intro δ hδ
  set K := |C| / δ + 1 with hK
  have hKpos : 0 < K := by positivity
  refine ⟨K, fun T M hM => ?_⟩
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun ω => by positivity) (hint T M hM) K
  have h1 : K * P.real {ω | K ≤ Real.sqrt M * |B T M ω|} ≤ |C| :=
    hmarkov.trans ((hC T M hM).trans (le_abs_self C))
  have h2 : |C| ≤ K * δ := by rw [hK]; field_simp; nlinarith [abs_nonneg C]
  have h3 : P.real {ω | K ≤ Real.sqrt M * |B T M ω|} ≤ δ := by
    nlinarith [measureReal_nonneg (μ := P) (s := {ω | K ≤ Real.sqrt M * |B T M ω|})]
  exact (measureReal_mono (Set.setOf_subset_setOf.mpr fun ω h => h.le)).trans h3

omit [IsProbabilityMeasure P] in
/-- A deterministic term with sqrt(M) |b_{T,M}| <= C is O_p(M^(-1/2)) uniformly. -/
theorem uniformlyRootM_det (b : ℕ → ℕ → ℝ) {C : ℝ}
    (h : ∀ T M : ℕ, 2 ≤ M → Real.sqrt M * |b T M| ≤ C) :
    UniformlyRootM P fun T M (_ : Ω) => b T M := by
  intro δ hδ
  refine ⟨C, fun T M hM => ?_⟩
  have : {ω : Ω | C < Real.sqrt M * |b T M|} = ∅ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
    exact h T M hM
  rw [this, measureReal_empty]
  exact hδ.le

/-- sqrt(M) B = O_p(1) uniformly implies B = O_p(1) uniformly, since sqrt(M) >= 1. -/
theorem uniformlyBounded_of_rootM {B : ℕ → ℕ → Ω → ℝ} (h : UniformlyRootM P B) :
    UniformlyBounded P B := by
  intro δ hδ
  obtain ⟨K, hK⟩ := h δ hδ
  refine ⟨max K 0, Eventually.of_forall fun T M hM =>
    (measureReal_mono fun ω hω => ?_).trans (hK T M hM)⟩
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hs := one_le_sqrt_of_two_le hM
  have : |B T M ω| ≤ Real.sqrt M * |B T M ω| := by nlinarith [abs_nonneg (B T M ω)]
  linarith [le_max_left K 0]

theorem uniformlyBounded_add_const {A : ℕ → ℕ → Ω → ℝ} (h : UniformlyBounded P A)
    (c : ℕ → ℝ) {Kc : ℝ} (hc : ∀ T, |c T| ≤ Kc) :
    UniformlyBounded P fun T M ω => c T + A T M ω := by
  intro δ hδ
  obtain ⟨K, hK⟩ := h δ hδ
  refine ⟨Kc + K, hK.mono fun T hT M hM => (measureReal_mono fun ω hω => ?_).trans (hT M hM)⟩
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have := abs_add_le (c T) (A T M ω)
  linarith [hc T]

theorem uniformlyToZero_add {A1 A2 : ℕ → ℕ → Ω → ℝ} (h1 : UniformlyToZero P A1)
    (h2 : UniformlyToZero P A2) : UniformlyToZero P fun T M ω => A1 T M ω + A2 T M ω := by
  intro η hη δ hδ
  filter_upwards [h1 (η / 2) (by linarith) (δ / 2) (by linarith),
    h2 (η / 2) (by linarith) (δ / 2) (by linarith)] with T hT1 hT2 M hM
  have hsub : {ω | η ≤ |A1 T M ω + A2 T M ω|}
      ⊆ {ω | η / 2 ≤ |A1 T M ω|} ∪ {ω | η / 2 ≤ |A2 T M ω|} := by
    intro ω hω
    by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hc hω
    linarith [abs_add_le (A1 T M ω) (A2 T M ω)]
  have := measureReal_le_of_subset_union hsub (hT1 M hM) (hT2 M hM)
  linarith

theorem uniformlyToZero_sum {ι : Type*} (s : Finset ι) {A : ι → ℕ → ℕ → Ω → ℝ}
    (h : ∀ i ∈ s, UniformlyToZero P (A i)) :
    UniformlyToZero P fun T M ω => ∑ i ∈ s, A i T M ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro η hη δ hδ
    exact Eventually.of_forall fun T M _ => by
      have : {ω : Ω | η ≤ |∑ i ∈ (∅ : Finset ι), A i T M ω|} = ∅ := by
        ext ω; simp [not_le.mpr hη]
      rw [this, measureReal_empty]; exact hδ.le
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact uniformlyToZero_add (h j (Finset.mem_insert_self j s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- uniform o_p(1) times uniform O_p(1) is uniform o_p(1). -/
theorem uniformlyToZero_mul_bounded {X Y : ℕ → ℕ → Ω → ℝ} (hX : UniformlyToZero P X)
    (hY : UniformlyBounded P Y) : UniformlyToZero P fun T M ω => X T M ω * Y T M ω := by
  intro η hη δ hδ
  obtain ⟨K, hK⟩ := hY (δ / 2) (by linarith)
  set K' := max K 1
  have hK'pos : 0 < K' := lt_of_lt_of_le one_pos (le_max_right K 1)
  filter_upwards [hK, hX (η / K') (by positivity) (δ / 2) (by linarith)] with T hKT hXT M hM
  have hsub : {ω | η ≤ |X T M ω * Y T M ω|}
      ⊆ {ω | K < |Y T M ω|} ∪ {ω | η / K' ≤ |X T M ω|} := by
    intro ω hω
    by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt, not_le] at hc hω
    rw [abs_mul] at hω
    have hY' : |Y T M ω| ≤ K' := hc.1.trans (le_max_left K 1)
    have hX' : |X T M ω| * K' < η := by have := hc.2; rwa [lt_div_iff₀ hK'pos] at this
    nlinarith [abs_nonneg (X T M ω), abs_nonneg (Y T M ω)]
  have := measureReal_le_of_subset_union hsub (hKT M hM) (hXT M hM)
  linarith

omit [IsProbabilityMeasure P] in
/-- A deterministic sequence c_T -> 0 is uniformly o_p(1). -/
theorem uniformlyToZero_det (c : ℕ → ℝ) (hc : Tendsto c atTop (𝓝 0)) :
    UniformlyToZero P fun T (_ : ℕ) (_ : Ω) => c T := by
  intro η hη δ hδ
  have habs : Tendsto (fun T => |c T|) atTop (𝓝 0) := by simpa using hc.abs
  filter_upwards [habs.eventually (gt_mem_nhds hη)] with T hT M _
  have : {ω : Ω | η ≤ |c T|} = ∅ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]; exact hT
  rw [this, measureReal_empty]
  exact hδ.le

/-! Uniform consistency of the plug-in parameters (beta-bar, H-hat, R-hat). -/

/-- thetahat_{T,M} -> theta_0 in probability as T -> infinity, uniformly in M >= 2. -/
def UniformlyConsistent {Θ : Type*} [TopologicalSpace Θ] (P : Measure Ω)
    (θhat : ℕ → ℕ → Ω → Θ) (θ0 : Θ) : Prop :=
  ∀ U ∈ 𝓝 θ0, ∀ δ > 0, ∀ᶠ T in atTop, ∀ M : ℕ, 2 ≤ M → P.real {ω | θhat T M ω ∉ U} ≤ δ

/-- Hypothesis 2 of B8 in Markov form: if each run has E|V_{T,m} - v_0| <= e_T with
e_T -> 0, the sample mean of runs 0, ..., M - 1 converges to v_0 uniformly in M, because
E|mean - v_0| <= e_T for every M by the triangle inequality. -/
theorem sample_mean_uniformlyToZero (V : ℕ → ℕ → Ω → ℝ) (v0 : ℝ) (e : ℕ → ℝ)
    (he : Tendsto e atTop (𝓝 0)) (hint : ∀ T m, Integrable (V T m) P)
    (hE : ∀ T m, ∫ ω, |V T m ω - v0| ∂P ≤ e T) :
    UniformlyToZero P fun T M ω => (1 / (M : ℝ)) * ∑ m ∈ Finset.range M, V T m ω - v0 := by
  intro η hη δ hδ
  filter_upwards [he.eventually (gt_mem_nhds (show (0 : ℝ) < η * δ by positivity))]
    with T heT M hM
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  -- mean - v_0 = (1/M) sum (V_m - v_0), so E|mean - v_0| <= (1/M) sum E|V_m - v_0| <= e_T.
  have hrw : ∀ ω, (1 / (M : ℝ)) * ∑ m ∈ Finset.range M, V T m ω - v0
      = (1 / (M : ℝ)) * ∑ m ∈ Finset.range M, (V T m ω - v0) := fun ω => by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  have hdev : ∀ m, Integrable (fun ω => |V T m ω - v0|) P :=
    fun m => ((hint T m).sub (integrable_const v0)).abs
  have hbound : ∀ ω, |(1 / (M : ℝ)) * ∑ m ∈ Finset.range M, V T m ω - v0|
      ≤ (1 / (M : ℝ)) * ∑ m ∈ Finset.range M, |V T m ω - v0| := fun ω => by
    rw [hrw ω, abs_mul, abs_of_pos (one_div_pos.mpr hMpos)]
    gcongr
    exact Finset.abs_sum_le_sum_abs _ _
  have hint_b : Integrable (fun ω => (1 / (M : ℝ)) * ∑ m ∈ Finset.range M, |V T m ω - v0|) P :=
    (integrable_finsetSum _ fun m _ => hdev m).const_mul _
  have hEb : ∫ ω, (1 / (M : ℝ)) * ∑ m ∈ Finset.range M, |V T m ω - v0| ∂P ≤ e T := by
    rw [integral_const_mul, integral_finsetSum _ fun m _ => hdev m]
    calc 1 / (M : ℝ) * ∑ m ∈ Finset.range M, ∫ ω, |V T m ω - v0| ∂P
        ≤ 1 / (M : ℝ) * ∑ m ∈ Finset.range M, e T := by gcongr with m; exact hE T m
      _ = e T := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun ω => show (0 : ℝ) ≤ _ from mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg M))
      (Finset.sum_nonneg fun m _ => abs_nonneg _)) hint_b η
  have hsub : {ω | η ≤ |(1 / (M : ℝ)) * ∑ m ∈ Finset.range M, V T m ω - v0|}
      ⊆ {ω | η ≤ (1 / (M : ℝ)) * ∑ m ∈ Finset.range M, |V T m ω - v0|} :=
    fun ω hω => le_trans hω (hbound ω)
  have h1 : η * P.real {ω | η ≤ (1 / (M : ℝ)) * ∑ m ∈ Finset.range M, |V T m ω - v0|} ≤ η * δ :=
    (hmarkov.trans hEb).trans heT.le
  exact (measureReal_mono hsub).trans (le_of_mul_le_mul_left h1 hη)

/-- A random vector in R^I (sup norm) is uniformly consistent when every coordinate is:
the event that thetahat leaves a ball is contained in the union over coordinates of the events
that one coordinate is far off. -/
theorem uniformlyConsistent_pi {I : Type*} [Fintype I] (θhat : ℕ → ℕ → Ω → I → ℝ) (θ0 : I → ℝ)
    (h : ∀ i, UniformlyToZero P fun T M ω => θhat T M ω i - θ0 i) :
    UniformlyConsistent P θhat θ0 := by
  intro U hU δ hδ
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  set n := Fintype.card I
  have hδ' : 0 < δ / (n + 1) := by positivity
  have hall : ∀ᶠ T in atTop, ∀ i, ∀ M : ℕ, 2 ≤ M →
      P.real {ω | ε ≤ |θhat T M ω i - θ0 i|} ≤ δ / (n + 1) :=
    Filter.eventually_all.mpr fun i => h i ε hε _ hδ'
  filter_upwards [hall] with T hT M hM
  have hsub : {ω | θhat T M ω ∉ U}
      ⊆ ⋃ i ∈ (Finset.univ : Finset I), {ω | ε ≤ |θhat T M ω i - θ0 i|} := by
    intro ω hω
    by_contra hc
    simp only [Set.mem_iUnion, Finset.mem_univ, Set.mem_ofPred_eq, not_exists, exists_const,
      not_le] at hc
    exact hω (hball ((dist_pi_lt_iff hε).mpr fun i => by rw [Real.dist_eq]; exact hc i))
  calc P.real {ω | θhat T M ω ∉ U}
      ≤ ∑ i ∈ (Finset.univ : Finset I), P.real {ω | ε ≤ |θhat T M ω i - θ0 i|} :=
        (measureReal_mono hsub (measure_ne_top P _)).trans (measureReal_biUnion_finset_le _ _)
    _ ≤ ∑ i ∈ (Finset.univ : Finset I), δ / (n + 1) := Finset.sum_le_sum fun i _ => hT i M hM
    _ ≤ δ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith

/-! The decomposition of B8. -/

/-- If phi is continuous at theta_0 and thetahat is uniformly consistent, each coordinate of
phi(thetahat) - phi(theta_0) is uniformly o_p(1). -/
theorem continuous_coord_uniformlyToZero {Θ κ : Type*} [TopologicalSpace Θ] (φ : Θ → κ → ℝ)
    (θ0 : Θ) (hφ : ContinuousAt φ θ0) (θhat : ℕ → ℕ → Ω → Θ)
    (hθ : UniformlyConsistent P θhat θ0) (k : κ) :
    UniformlyToZero P fun T M ω => φ (θhat T M ω) k - φ θ0 k := by
  intro η hη δ hδ
  have hk : ContinuousAt (fun θ => φ θ k) θ0 := (continuous_apply k).continuousAt.comp hφ
  have hU : {θ | |φ θ k - φ θ0 k| < η} ∈ 𝓝 θ0 :=
    (Metric.tendsto_nhds.mp hk η hη).mono fun θ hθ => by rwa [Real.dist_eq] at hθ
  filter_upwards [hθ _ hU δ hδ] with T hT M hM
  refine (measureReal_mono fun ω hω => ?_).trans (hT M hM)
  simp only [Set.mem_ofPred_eq, not_lt] at hω ⊢
  exact hω

/-- B8, abstract form. The estimator is F(thetahat, mhat) = sum_k phi_k(thetahat) mhat_k, linear
in the moment estimates mhat (C-hat and Sigma-hat) with coefficients phi_k continuous at
theta_0 = (beta_0, H, R). Hypotheses: thetahat uniformly consistent (hypothesis 2 of B8),
T m_T bounded, each Z_k = T (mhat_k - m_{T,k}) uniformly O_p(M^(-1/2)) (hypothesis 3), and
T (F(theta_0, m_T) - b_T) -> 0 (B4). Conclusion: T (bhat - b_T) - B is uniformly o_p(1), and
B = sum_k phi_k(theta_0) Z_k is uniformly O_p(M^(-1/2)); these are the two parts of (3.11). -/
theorem B8_plugin {Θ κ : Type*} [TopologicalSpace Θ] [Fintype κ] (φ : Θ → κ → ℝ) (θ0 : Θ)
    (hφ : ContinuousAt φ θ0) (θhat : ℕ → ℕ → Ω → Θ) (hθ : UniformlyConsistent P θhat θ0)
    (m : ℕ → κ → ℝ) {Km : ℝ} (hm : ∀ (T : ℕ) k, |(T : ℝ) * m T k| ≤ Km)
    (mhat : ℕ → ℕ → Ω → κ → ℝ)
    (hZ : ∀ k, UniformlyRootM P fun (T M : ℕ) ω => (T : ℝ) * (mhat T M ω k - m T k))
    (b : ℕ → ℝ) (hb : Tendsto (fun T : ℕ => (T : ℝ) * (∑ k, φ θ0 k * m T k - b T)) atTop (𝓝 0)) :
    UniformlyToZero P (fun (T M : ℕ) ω => (T : ℝ) * (∑ k, φ (θhat T M ω) k * mhat T M ω k - b T)
      - ∑ k, φ θ0 k * ((T : ℝ) * (mhat T M ω k - m T k))) ∧
    UniformlyRootM P (fun (T M : ℕ) ω => ∑ k, φ θ0 k * ((T : ℝ) * (mhat T M ω k - m T k))) := by
  refine ⟨?_, uniformlyRootM_sum _ fun k _ => uniformlyRootM_const_mul _ (hZ k)⟩
  -- T (F(thetahat, mhat) - b) - B = sum_k (phi_k(thetahat) - phi_k(theta_0)) (T m_k + Z_k)
  --   + T (F(theta_0, m) - b): uniform o_p(1) times uniform O_p(1), plus a deterministic o(1).
  have hA : UniformlyToZero P fun (T M : ℕ) ω => ∑ k, (φ (θhat T M ω) k - φ θ0 k)
      * ((T : ℝ) * m T k + (T : ℝ) * (mhat T M ω k - m T k)) :=
    uniformlyToZero_sum _ fun k _ => uniformlyToZero_mul_bounded
      (continuous_coord_uniformlyToZero φ θ0 hφ θhat hθ k)
      (uniformlyBounded_add_const (uniformlyBounded_of_rootM (hZ k)) (fun T : ℕ => (T : ℝ) * m T k)
        fun T => hm T k)
  have hsum := uniformlyToZero_add hA (uniformlyToZero_det (P := P) _ hb)
  have key : ∀ (T M : ℕ) ω, (T : ℝ) * (∑ k, φ (θhat T M ω) k * mhat T M ω k - b T)
      - ∑ k, φ θ0 k * ((T : ℝ) * (mhat T M ω k - m T k))
      = ∑ k, (φ (θhat T M ω) k - φ θ0 k) * ((T : ℝ) * m T k + (T : ℝ) * (mhat T M ω k - m T k))
        + (T : ℝ) * (∑ k, φ θ0 k * m T k - b T) := by
    intro T M ω
    have e1 : ∑ k, (φ (θhat T M ω) k - φ θ0 k) * ((T : ℝ) * m T k
        + (T : ℝ) * (mhat T M ω k - m T k))
        = ∑ k, ((T : ℝ) * (φ (θhat T M ω) k * mhat T M ω k) - (T : ℝ) * (φ θ0 k * mhat T M ω k)) :=
      Finset.sum_congr rfl fun k _ => by ring
    have e2 : ∑ k, φ θ0 k * ((T : ℝ) * (mhat T M ω k - m T k))
        = ∑ k, ((T : ℝ) * (φ θ0 k * mhat T M ω k) - (T : ℝ) * (φ θ0 k * m T k)) :=
      Finset.sum_congr rfl fun k _ => by ring
    rw [e1, e2, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  intro η hη δ hδ
  filter_upwards [hsum η hη δ hδ] with T hT M hM
  have hset : {ω | η ≤ |(T : ℝ) * (∑ k, φ (θhat T M ω) k * mhat T M ω k - b T)
      - ∑ k, φ θ0 k * ((T : ℝ) * (mhat T M ω k - m T k))|}
      = {ω | η ≤ |∑ k, (φ (θhat T M ω) k - φ θ0 k) * ((T : ℝ) * m T k
        + (T : ℝ) * (mhat T M ω k - m T k)) + (T : ℝ) * (∑ k, φ θ0 k * m T k - b T)|} := by
    ext ω; simp only [Set.mem_ofPred_eq, key T M ω]
  rw [hset]
  exact hT M hM

/-! Hypothesis 3 of B8: with fourth moments, a sample covariance is O_p(M^(-1/2)) uniformly. -/

omit [IsProbabilityMeasure P] in
/-- UniformlyRootM depends only on M >= 2. -/
theorem uniformlyRootM_congr {B B' : ℕ → ℕ → Ω → ℝ} (h : UniformlyRootM P B)
    (heq : ∀ T M : ℕ, 2 ≤ M → ∀ ω, B' T M ω = B T M ω) : UniformlyRootM P B' := by
  intro δ hδ
  obtain ⟨K, hK⟩ := h δ hδ
  refine ⟨K, fun T M hM => le_of_eq_of_le ?_ (hK T M hM)⟩
  congr 1; ext ω; simp only [Set.mem_ofPred_eq, heq T M hM ω]

/-- E(sum_{m<M} Z_m)^2 <= M v for pairwise independent Z_m with mean zero and E Z_m^2 <= v. -/
theorem sum_sq_moment_le (Z : ℕ → Ω → ℝ) (M : ℕ) {v : ℝ} (hZ : ∀ m, MemLp (Z m) 2 P)
    (h0 : ∀ m, ∫ ω, Z m ω ∂P = 0) (hv : ∀ m, ∫ ω, Z m ω ^ 2 ∂P ≤ v)
    (hind : Pairwise fun m l => IndepFun (Z m) (Z l) P) :
    ∫ ω, (∑ m ∈ Finset.range M, Z m ω) ^ 2 ∂P ≤ M * v := by
  -- Mean zero, so the second moment of the sum is its variance, which adds up.
  have hS : MemLp (∑ m ∈ Finset.range M, Z m) 2 P := memLp_finsetSum' _ fun m _ => hZ m
  have hvar := IndepFun.variance_sum (μ := P) (s := Finset.range M) (fun m _ => hZ m)
    fun m _ l _ hml => hind hml
  have hS0 : ∫ ω, (∑ m ∈ Finset.range M, Z m) ω ∂P = 0 := by
    simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun m _ => (hZ m).integrable one_le_two]
    simp [h0]
  have hvarZ : ∀ m, variance (Z m) P = ∫ ω, Z m ω ^ 2 ∂P := fun m => by
    rw [variance_eq_sub (hZ m), h0 m]; simp
  rw [variance_eq_sub hS, hS0] at hvar
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero] at hvar
  have hfun : (fun ω => (∑ m ∈ Finset.range M, Z m ω) ^ 2)
      = (∑ m ∈ Finset.range M, Z m) ^ 2 := by ext ω; simp [Finset.sum_apply]
  rw [hfun, hvar]
  calc ∑ m ∈ Finset.range M, variance (Z m) P ≤ ∑ m ∈ Finset.range M, v :=
        Finset.sum_le_sum fun m _ => (hvarZ m).le.trans (hv m)
    _ = M * v := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- sum_m (a_m - abar)(b_m - bbar) = sum_m a_m b_m - (sum a)(sum b) / M, with the means of
a and b over m < M. -/
theorem sum_centered_prod (a b : ℕ → ℝ) (M : ℕ) (hM : 0 < M) :
    ∑ m ∈ Finset.range M, (a m - (1 / (M : ℝ)) * ∑ l ∈ Finset.range M, a l)
      * (b m - (1 / (M : ℝ)) * ∑ l ∈ Finset.range M, b l)
      = ∑ m ∈ Finset.range M, a m * b m
        - (∑ m ∈ Finset.range M, a m) * (∑ m ∈ Finset.range M, b m) / M := by
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  set A := ∑ l ∈ Finset.range M, a l
  set B := ∑ l ∈ Finset.range M, b l
  have hexp : ∀ m, (a m - 1 / (M : ℝ) * A) * (b m - 1 / (M : ℝ) * B)
      = a m * b m - (B / M) * a m - (A / M) * b m + A * B / ((M : ℝ) * M) := fun m => by
    field_simp; ring
  simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  field_simp
  ring

/-- Hypothesis 3 of B8, in the form of property (P5). For each T, runs m = 0, 1, ... give
pairs (X_m, Y_m) that are pairwise independent across m, with means mu_X, mu_Y and covariance
c, all the same for every run, and with the variances of X_m, of Y_m and of the centred product
(X_m - mu_X)(Y_m - mu_Y) at most K. Then the sample covariance with divisor M - 1,
S_M = (M - 1)^(-1) sum_{m<M} (X_m - Xbar)(Y_m - Ybar), satisfies sqrt(M) (S_M - c) = O_p(1)
uniformly in T and M >= 2. Applied to X = sqrt(T) (H_T(betahat) - H)_ac, Y = sqrt(T)
(betahat - beta_0)_c and to Y with Y, this gives the rate of T C-hat and T Sigma-hat. The
variance of the centred product is bounded when the second moments of X and Y and the variance
of X Y are, since x y - c = (X Y - E X Y) - mu_X (Y - mu_Y) - mu_Y (X - mu_X). -/
theorem sample_cov_rootM_of_second_moments (X Y : ℕ → ℕ → Ω → ℝ) (μX μY c : ℕ → ℝ) {K : ℝ}
    (hXm : ∀ T m, Measurable (X T m)) (hYm : ∀ T m, Measurable (Y T m))
    (hind : ∀ T, Pairwise fun m l =>
      IndepFun (fun ω => (X T m ω, Y T m ω)) (fun ω => (X T l ω, Y T l ω)) P)
    (hμX : ∀ T m, ∫ ω, X T m ω ∂P = μX T) (hμY : ∀ T m, ∫ ω, Y T m ω ∂P = μY T)
    (hc : ∀ T m, ∫ ω, (X T m ω - μX T) * (Y T m ω - μY T) ∂P = c T)
    (hX2 : ∀ T m, Integrable (fun ω => (X T m ω - μX T) ^ 2) P ∧
      ∫ ω, (X T m ω - μX T) ^ 2 ∂P ≤ K)
    (hY2 : ∀ T m, Integrable (fun ω => (Y T m ω - μY T) ^ 2) P ∧
      ∫ ω, (Y T m ω - μY T) ^ 2 ∂P ≤ K)
    (hXY2 : ∀ T m, Integrable (fun ω => ((X T m ω - μX T) * (Y T m ω - μY T)) ^ 2) P ∧
      ∫ ω, ((X T m ω - μX T) * (Y T m ω - μY T) - c T) ^ 2 ∂P ≤ K) :
    UniformlyRootM P fun T M ω =>
      (1 / ((M : ℝ) - 1)) * ∑ m ∈ Finset.range M,
        (X T m ω - (1 / (M : ℝ)) * ∑ l ∈ Finset.range M, X T l ω)
        * (Y T m ω - (1 / (M : ℝ)) * ∑ l ∈ Finset.range M, Y T l ω) - c T := by
  -- Centred variables x = X - mu_X, y = Y - mu_Y and w = x y - c, all pairwise independent
  -- across runs and in L^2.
  set x : ℕ → ℕ → Ω → ℝ := fun T m ω => X T m ω - μX T
  set y : ℕ → ℕ → Ω → ℝ := fun T m ω => Y T m ω - μY T
  set w : ℕ → ℕ → Ω → ℝ := fun T m ω => x T m ω * y T m ω - c T
  have hx_meas : ∀ T m, Measurable (x T m) := fun T m => (hXm T m).sub_const _
  have hy_meas : ∀ T m, Measurable (y T m) := fun T m => (hYm T m).sub_const _
  have hx2 : ∀ T m, Integrable (fun ω => x T m ω ^ 2) P ∧ ∫ ω, x T m ω ^ 2 ∂P ≤ 1 + K :=
    fun T m => ⟨(hX2 T m).1, by linarith [(hX2 T m).2]⟩
  have hy2 : ∀ T m, Integrable (fun ω => y T m ω ^ 2) P ∧ ∫ ω, y T m ω ^ 2 ∂P ≤ 1 + K :=
    fun T m => ⟨(hY2 T m).1, by linarith [(hY2 T m).2]⟩
  have hxL2 : ∀ T m, MemLp (x T m) 2 P := fun T m =>
    (memLp_two_iff_integrable_sq (hx_meas T m).aestronglyMeasurable).mpr (hx2 T m).1
  have hyL2 : ∀ T m, MemLp (y T m) 2 P := fun T m =>
    (memLp_two_iff_integrable_sq (hy_meas T m).aestronglyMeasurable).mpr (hy2 T m).1
  have hx0 : ∀ T m, ∫ ω, x T m ω ∂P = 0 := fun T m => by
    have hXi : Integrable (X T m) P := (((hxL2 T m).integrable one_le_two).add
      (integrable_const (μX T))).congr (Eventually.of_forall fun ω => by simp [x])
    simp only [x]; rw [integral_sub hXi (integrable_const _), hμX]; simp
  have hy0 : ∀ T m, ∫ ω, y T m ω ∂P = 0 := fun T m => by
    have hYi : Integrable (Y T m) P := (((hyL2 T m).integrable one_le_two).add
      (integrable_const (μY T))).congr (Eventually.of_forall fun ω => by simp [y])
    simp only [y]; rw [integral_sub hYi (integrable_const _), hμY]; simp
  have hK0 : 0 ≤ K := (integral_nonneg fun ω => sq_nonneg _).trans (hX2 0 0).2
  -- Pairwise independence across runs of x, y and w, as functions of the pairs.
  have hindx : ∀ T, Pairwise fun m l => IndepFun (x T m) (x T l) P := fun T m l hml =>
    (hind T hml).comp (measurable_fst.sub_const _) (measurable_fst.sub_const _)
  have hindy : ∀ T, Pairwise fun m l => IndepFun (y T m) (y T l) P := fun T m l hml =>
    (hind T hml).comp (measurable_snd.sub_const _) (measurable_snd.sub_const _)
  have hmw : Measurable fun q : ℝ × ℝ => q.1 * q.2 := measurable_fst.mul measurable_snd
  have hindw : ∀ T, Pairwise fun m l => IndepFun (w T m) (w T l) P := fun T m l hml =>
    (hind T hml).comp (((measurable_fst.sub_const (μX T)).mul
      (measurable_snd.sub_const (μY T))).sub_const (c T))
      (((measurable_fst.sub_const (μX T)).mul (measurable_snd.sub_const (μY T))).sub_const (c T))
  -- w = x y - c has mean zero and E w^2 <= K.
  have hxyL2 : ∀ T m, MemLp (fun ω => x T m ω * y T m ω) 2 P := fun T m =>
    (memLp_two_iff_integrable_sq ((hx_meas T m).mul (hy_meas T m)).aestronglyMeasurable).mpr
      (hXY2 T m).1
  have hwL2 : ∀ T m, MemLp (w T m) 2 P := fun T m => (hxyL2 T m).sub (memLp_const (c T))
  have hw0 : ∀ T m, ∫ ω, w T m ω ∂P = 0 := fun T m => by
    simp only [w]
    rw [integral_sub ((hxyL2 T m).integrable one_le_two) (integrable_const _)]
    have := hc T m
    simp only [x, y] at this ⊢
    rw [this]; simp
  have hw2 : ∀ T m, ∫ ω, w T m ω ^ 2 ∂P ≤ K := fun T m => (hXY2 T m).2
  have hSw : ∀ T M, ∫ ω, (∑ m ∈ Finset.range M, w T m ω) ^ 2 ∂P ≤ M * K := fun T M =>
    sum_sq_moment_le (w T) M (hwL2 T) (hw0 T) (hw2 T) (hindw T)
  have hSx : ∀ T M, ∫ ω, (∑ m ∈ Finset.range M, x T m ω) ^ 2 ∂P ≤ M * (1 + K) := fun T M =>
    sum_sq_moment_le (x T) M (hxL2 T) (hx0 T) (fun m => (hx2 T m).2) (hindx T)
  have hSy : ∀ T M, ∫ ω, (∑ m ∈ Finset.range M, y T m ω) ^ 2 ∂P ≤ M * (1 + K) := fun T M =>
    sum_sq_moment_le (y T) M (hyL2 T) (hy0 T) (fun m => (hy2 T m).2) (hindy T)
  have hsum_sq_int : ∀ (z : ℕ → Ω → ℝ), (∀ m, MemLp (z m) 2 P) → ∀ M,
      Integrable (fun ω => (∑ m ∈ Finset.range M, z m ω) ^ 2) P := fun z hz M => by
    have := (memLp_finsetSum (Finset.range M) fun m _ => hz m).integrable_sq
    simpa using this
  -- Facts about M >= 2: M - 1 > 0, M / (M - 1) <= 2 and sqrt(M) / (M - 1) <= 2.
  have hMfacts : ∀ M : ℕ, 2 ≤ M → 0 < (M : ℝ) - 1 ∧ (M : ℝ) ≤ 2 * ((M : ℝ) - 1) ∧
      Real.sqrt M ≤ 2 * ((M : ℝ) - 1) := fun M hM => by
    have hM' : (2 : ℝ) ≤ M := by exact_mod_cast hM
    have hsq : Real.sqrt M ≤ M := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
    refine ⟨by linarith, by linarith, by linarith⟩
  -- S_M - c = (M-1)^-1 sum w + c / (M-1) - (sum x)(sum y) / (M (M-1)); each term is handled
  -- by Chebyshev, by a deterministic bound and by Markov respectively.
  have h1 : UniformlyRootM P fun T M ω =>
      (1 / ((M : ℝ) - 1)) * ∑ m ∈ Finset.range M, w T m ω := by
    refine uniformlyRootM_of_sq_moment (C := 4 * K) (fun T M hM => ?_) (fun T M hM => ?_)
    · refine ((hsum_sq_int (w T) (hwL2 T) M).const_mul ((M : ℝ) / ((M : ℝ) - 1) ^ 2)).congr
        (Eventually.of_forall fun ω => ?_)
      have := (hMfacts M hM).1
      field_simp
    · obtain ⟨hpos, hle, -⟩ := hMfacts M hM
      have hfun : (fun ω => (M : ℝ) * ((1 / ((M : ℝ) - 1)) * ∑ m ∈ Finset.range M, w T m ω) ^ 2)
          = fun ω => ((M : ℝ) / ((M : ℝ) - 1) ^ 2) * (∑ m ∈ Finset.range M, w T m ω) ^ 2 := by
        ext ω; field_simp
      rw [hfun, integral_const_mul]
      have hS := hSw T M
      have hratio : (M : ℝ) / ((M : ℝ) - 1) ^ 2 * ((M : ℝ) * K) ≤ 4 * K := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [mul_le_mul hle hle (by positivity) (by positivity)]
      calc _ ≤ (M : ℝ) / ((M : ℝ) - 1) ^ 2 * ((M : ℝ) * K) :=
            mul_le_mul_of_nonneg_left hS (by positivity)
        _ ≤ 4 * K := hratio
  have hcK : ∀ T, |c T| ≤ 1 + K := fun T => by
    have hxyi : Integrable (fun ω => x T 0 ω * y T 0 ω) P := (hxyL2 T 0).integrable one_le_two
    have hb : Integrable (fun ω => (x T 0 ω ^ 2 + y T 0 ω ^ 2) / 2) P :=
      ((hx2 T 0).1.add (hy2 T 0).1).div_const 2
    have habs := integrable_of_nonneg_le (continuous_abs.measurable.comp ((hx_meas T 0).mul (hy_meas T 0)))
      hb (fun ω => abs_nonneg _) fun ω => show |x T 0 ω * y T 0 ω| ≤ (x T 0 ω ^ 2 + y T 0 ω ^ 2) / 2
        by rw [abs_mul]; nlinarith [sq_nonneg (|x T 0 ω| - |y T 0 ω|), sq_abs (x T 0 ω),
          sq_abs (y T 0 ω)]
    have hcxy : ∫ ω, x T 0 ω * y T 0 ω ∂P = c T := hc T 0
    rw [← hcxy]
    refine (abs_integral_le_integral_abs).trans (habs.2.trans ?_)
    rw [integral_div, integral_add (hx2 T 0).1 (hy2 T 0).1]
    linarith [(hx2 T 0).2, (hy2 T 0).2]
  have h2 : UniformlyRootM P fun T M (_ : Ω) => c T / ((M : ℝ) - 1) := by
    refine uniformlyRootM_det _ (C := 2 * (1 + K)) fun T M hM => ?_
    obtain ⟨hpos, -, hs⟩ := hMfacts M hM
    rw [abs_div, abs_of_pos hpos, mul_div_assoc', div_le_iff₀ hpos]
    nlinarith [hcK T, abs_nonneg (c T), Real.sqrt_nonneg M]
  -- Markov bound for the third term, for each T and M >= 2:
  -- sqrt(M) |Sx Sy| / (M (M - 1)) <= sqrt(M) (Sx^2 + Sy^2) / (2 M (M - 1)).
  have h3aux : ∀ T M : ℕ, 2 ≤ M →
      Integrable (fun ω => Real.sqrt M * |-((∑ m ∈ Finset.range M, x T m ω)
        * (∑ m ∈ Finset.range M, y T m ω)) / ((M : ℝ) * ((M : ℝ) - 1))|) P ∧
      ∫ ω, Real.sqrt M * |-((∑ m ∈ Finset.range M, x T m ω)
        * (∑ m ∈ Finset.range M, y T m ω)) / ((M : ℝ) * ((M : ℝ) - 1))| ∂P ≤ 2 * (1 + K) := by
    intro T M hM
    obtain ⟨hpos, -, hs⟩ := hMfacts M hM
    have hM0 : (0 : ℝ) < M := by linarith
    set Sx := fun ω => ∑ m ∈ Finset.range M, x T m ω
    set Sy := fun ω => ∑ m ∈ Finset.range M, y T m ω
    have hpt : ∀ ω, Real.sqrt M * |-(Sx ω * Sy ω) / ((M : ℝ) * ((M : ℝ) - 1))|
        ≤ Real.sqrt M / (2 * (M : ℝ) * ((M : ℝ) - 1)) * (Sx ω ^ 2 + Sy ω ^ 2) := by
      intro ω
      rw [abs_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < M * (M - 1)), abs_mul]
      have hab : |Sx ω| * |Sy ω| ≤ (Sx ω ^ 2 + Sy ω ^ 2) / 2 := by
        nlinarith [sq_nonneg (|Sx ω| - |Sy ω|), sq_abs (Sx ω), sq_abs (Sy ω)]
      have hden : (0 : ℝ) < M * (M - 1) := by positivity
      calc Real.sqrt M * (|Sx ω| * |Sy ω| / ((M : ℝ) * ((M : ℝ) - 1)))
          ≤ Real.sqrt M * ((Sx ω ^ 2 + Sy ω ^ 2) / 2 / ((M : ℝ) * ((M : ℝ) - 1))) := by
            gcongr
        _ = Real.sqrt M / (2 * (M : ℝ) * ((M : ℝ) - 1)) * (Sx ω ^ 2 + Sy ω ^ 2) := by
            field_simp
    have hbint : Integrable (fun ω => Real.sqrt M / (2 * (M : ℝ) * ((M : ℝ) - 1))
        * (Sx ω ^ 2 + Sy ω ^ 2)) P :=
      ((hsum_sq_int (x T) (hxL2 T) M).add (hsum_sq_int (y T) (hyL2 T) M)).const_mul _
    have hSxm : Measurable Sx := Finset.measurable_sum _ fun m _ => hx_meas T m
    have hSym : Measurable Sy := Finset.measurable_sum _ fun m _ => hy_meas T m
    have hmeas : Measurable fun ω => Real.sqrt M *
        |-(Sx ω * Sy ω) / ((M : ℝ) * ((M : ℝ) - 1))| := by fun_prop
    refine ⟨(integrable_of_nonneg_le hmeas hbint (fun ω => by positivity) hpt).1, ?_⟩
    refine (integral_mono_of_nonneg (Eventually.of_forall fun ω => by positivity) hbint
      (Eventually.of_forall hpt)).trans ?_
    have hix : Integrable (fun ω => Sx ω ^ 2) P := hsum_sq_int (x T) (hxL2 T) M
    have hiy : Integrable (fun ω => Sy ω ^ 2) P := hsum_sq_int (y T) (hyL2 T) M
    rw [integral_const_mul, integral_add hix hiy]
    have hsum : ∫ ω, Sx ω ^ 2 ∂P + ∫ ω, Sy ω ^ 2 ∂P ≤ 2 * (M * (1 + K)) := by
      linarith [hSx T M, hSy T M]
    calc Real.sqrt M / (2 * (M : ℝ) * ((M : ℝ) - 1)) * (∫ ω, Sx ω ^ 2 ∂P + ∫ ω, Sy ω ^ 2 ∂P)
        ≤ Real.sqrt M / (2 * (M : ℝ) * ((M : ℝ) - 1)) * (2 * (M * (1 + K))) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = Real.sqrt M * (1 + K) / ((M : ℝ) - 1) := by field_simp
      _ ≤ 2 * (1 + K) := by rw [div_le_iff₀ hpos]; nlinarith
  have h3 : UniformlyRootM P fun T M ω => -((∑ m ∈ Finset.range M, x T m ω)
      * (∑ m ∈ Finset.range M, y T m ω)) / ((M : ℝ) * ((M : ℝ) - 1)) :=
    uniformlyRootM_of_abs_moment (fun T M hM => (h3aux T M hM).1) fun T M hM => (h3aux T M hM).2
  -- Assemble.
  refine uniformlyRootM_congr (uniformlyRootM_add (uniformlyRootM_add h1 h2) h3)
    fun T M hM ω => ?_
  obtain ⟨hpos, -, -⟩ := hMfacts M hM
  have hM0 : 0 < M := by omega
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM0.ne'
  have hshift : ∀ (a : ℕ → ℝ) (μ : ℝ) (m : ℕ),
      a m - (1 / (M : ℝ)) * ∑ l ∈ Finset.range M, a l
        = (a m - μ) - (1 / (M : ℝ)) * ∑ l ∈ Finset.range M, (a l - μ) := fun a μ m => by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
    ring
  simp_rw [hshift (fun l => X T l ω) (μX T), hshift (fun l => Y T l ω) (μY T)]
  have hcp := sum_centered_prod (fun l => x T l ω) (fun l => y T l ω) M hM0
  simp only [x, y] at hcp
  rw [hcp]
  have hxy_w : ∑ m ∈ Finset.range M, (X T m ω - μX T) * (Y T m ω - μY T)
      = ∑ m ∈ Finset.range M, w T m ω + M * c T := by
    simp only [w, x, y, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    ring
  rw [hxy_w]
  simp only [x, y]
  field_simp
  ring

/-- Sufficient condition for property (P5), by the Cauchy-Schwarz inequality: if x and y have
fourth moments at most K and E[x y] = c, then E x^2, E y^2 and E (x y - c)^2 are at most
1 + K, with x^2 <= 1 + x^4 and (x y)^2 <= (x^4 + y^4) / 2. -/
theorem second_moments_of_fourth (x y : Ω → ℝ) (c : ℝ) {K : ℝ} (hx : Measurable x)
    (hy : Measurable y) (hc : ∫ ω, x ω * y ω ∂P = c)
    (hx4 : Integrable (fun ω => x ω ^ 4) P ∧ ∫ ω, x ω ^ 4 ∂P ≤ K)
    (hy4 : Integrable (fun ω => y ω ^ 4) P ∧ ∫ ω, y ω ^ 4 ∂P ≤ K) :
    (Integrable (fun ω => x ω ^ 2) P ∧ ∫ ω, x ω ^ 2 ∂P ≤ 1 + K) ∧
    (Integrable (fun ω => y ω ^ 2) P ∧ ∫ ω, y ω ^ 2 ∂P ≤ 1 + K) ∧
    (Integrable (fun ω => (x ω * y ω) ^ 2) P ∧ ∫ ω, (x ω * y ω - c) ^ 2 ∂P ≤ 1 + K) := by
  -- Second moments from fourth moments: z^2 <= 1 + z^4.
  have hsecond : ∀ (z : Ω → ℝ), Measurable z → Integrable (fun ω => z ω ^ 4) P →
      Integrable (fun ω => z ω ^ 2) P ∧ ∫ ω, z ω ^ 2 ∂P ≤ 1 + ∫ ω, z ω ^ 4 ∂P := by
    intro z hz hz4
    have hb : Integrable (fun ω => 1 + z ω ^ 4) P := (integrable_const 1).add hz4
    obtain ⟨hi, hle⟩ := integrable_of_nonneg_le (hz.pow_const 2) hb (fun ω => sq_nonneg _)
      fun ω => by nlinarith [sq_nonneg (z ω ^ 2 - 1)]
    refine ⟨hi, hle.trans (le_of_eq ?_)⟩
    rw [integral_add (integrable_const 1) hz4]; simp
  have hx2 := hsecond x hx hx4.1
  have hy2 := hsecond y hy hy4.1
  -- (x y)^2 <= (x^4 + y^4) / 2, so E (x y)^2 <= K.
  have hb : Integrable (fun ω => (x ω ^ 4 + y ω ^ 4) / 2) P := (hx4.1.add hy4.1).div_const 2
  obtain ⟨hi, hle⟩ := integrable_of_nonneg_le ((hx.mul hy).pow_const 2) hb (fun ω => sq_nonneg _)
    fun ω => show (x ω * y ω) ^ 2 ≤ (x ω ^ 4 + y ω ^ 4) / 2 by
      nlinarith [sq_nonneg (x ω ^ 2 - y ω ^ 2)]
  have hi2 : Integrable (fun ω => (x ω * y ω) ^ 2) P := hi
  have hxy2 : ∫ ω, (x ω * y ω) ^ 2 ∂P ≤ K := by
    refine hle.trans ?_
    rw [integral_div, integral_add hx4.1 hy4.1]
    linarith [hx4.2, hy4.2]
  -- E (x y - c)^2 = E (x y)^2 - c^2 <= K.
  have hxyi : Integrable (fun ω => x ω * y ω) P :=
    ((memLp_two_iff_integrable_sq (hx.mul hy).aestronglyMeasurable).mpr hi).integrable one_le_two
  have hexp : (fun ω => (x ω * y ω - c) ^ 2)
      = fun ω => (x ω * y ω) ^ 2 - 2 * c * (x ω * y ω) + c ^ 2 := by
    ext ω; ring
  have i1 : Integrable (fun ω => (x ω * y ω) ^ 2 - 2 * c * (x ω * y ω)) P :=
    hi2.sub (hxyi.const_mul _)
  have hw2 : ∫ ω, (x ω * y ω - c) ^ 2 ∂P ≤ K := by
    rw [hexp, integral_add i1 (integrable_const _), integral_sub hi2 (hxyi.const_mul _),
      integral_const_mul, hc]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    nlinarith [sq_nonneg c]
  have hK0 : 0 ≤ K := (integral_nonneg fun ω => sq_nonneg _).trans hxy2
  exact ⟨⟨hx2.1, hx2.2.trans (by linarith [hx4.2])⟩, ⟨hy2.1, hy2.2.trans (by linarith [hy4.2])⟩,
    ⟨hi2, by linarith⟩⟩

/-- Hypothesis 3 of B8 under the sufficient condition: fourth central moments at most K in
place of (P5). It is `sample_cov_rootM_of_second_moments` with (P5) from
`second_moments_of_fourth`. -/
theorem sample_cov_rootM (X Y : ℕ → ℕ → Ω → ℝ) (μX μY c : ℕ → ℝ) {K : ℝ}
    (hXm : ∀ T m, Measurable (X T m)) (hYm : ∀ T m, Measurable (Y T m))
    (hind : ∀ T, Pairwise fun m l =>
      IndepFun (fun ω => (X T m ω, Y T m ω)) (fun ω => (X T l ω, Y T l ω)) P)
    (hμX : ∀ T m, ∫ ω, X T m ω ∂P = μX T) (hμY : ∀ T m, ∫ ω, Y T m ω ∂P = μY T)
    (hc : ∀ T m, ∫ ω, (X T m ω - μX T) * (Y T m ω - μY T) ∂P = c T)
    (hX4 : ∀ T m, Integrable (fun ω => (X T m ω - μX T) ^ 4) P ∧
      ∫ ω, (X T m ω - μX T) ^ 4 ∂P ≤ K)
    (hY4 : ∀ T m, Integrable (fun ω => (Y T m ω - μY T) ^ 4) P ∧
      ∫ ω, (Y T m ω - μY T) ^ 4 ∂P ≤ K) :
    UniformlyRootM P fun T M ω =>
      (1 / ((M : ℝ) - 1)) * ∑ m ∈ Finset.range M,
        (X T m ω - (1 / (M : ℝ)) * ∑ l ∈ Finset.range M, X T l ω)
        * (Y T m ω - (1 / (M : ℝ)) * ∑ l ∈ Finset.range M, Y T l ω) - c T := by
  have h := fun T m => second_moments_of_fourth (P := P) (fun ω => X T m ω - μX T)
    (fun ω => Y T m ω - μY T) (c T) ((hXm T m).sub_const _) ((hYm T m).sub_const _) (hc T m)
    (hX4 T m) (hY4 T m)
  exact sample_cov_rootM_of_second_moments X Y μX μY c hXm hYm hind hμX hμY hc
    (fun T m => (h T m).1) (fun T m => (h T m).2.1) (fun T m => (h T m).2.2)

end Bias
