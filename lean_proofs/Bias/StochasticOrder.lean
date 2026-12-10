import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
Stochastic orders and uniform integrability used by B1, B3, B7 and B8 of
docs/assumptions_propositions_proofs.md. Nothing here is specific to the model; Mathlib has
convergence in probability (`TendstoInMeasure`) but no notion of a sequence bounded in
probability, so it is defined here.

All sequences are indexed by the sample length T and live on one probability space.
- `BoundedInProbability P X` is X_T = O_p(1): for every delta > 0 there is K with
  P(X_T > K) <= delta for all large T.
- X_T -> 0 in probability is Mathlib's `TendstoInMeasure P X atTop 0`, that is
  P(|X_T| >= eps) -> 0 for every eps > 0.

The results:
- Markov's inequality: a bounded moment of order q > 0 gives O_p(1)
  (`boundedInProbability_of_moment`).
- o_p(1) + o_p(1) = o_p(1) and o_p(1) O_p(1) = o_p(1) (`tendstoInMeasure_add`,
  `tendstoInMeasure_mul_bounded`).
- `UniformlyIntegrable P W`: every W_T is integrable and
  sup_T E[|W_T| 1{|W_T| >= K}] -> 0 as K -> infinity, the definition used in properties
  P3a, P3b and P4 of the proofs document. It is Mathlib's `UniformIntegrable W 1 P`
  (`uniformlyIntegrable_iff_uniformIntegrable` in `Bias/UniformIntegrability.lean`).
- Vitali: if W_T -> 0 in probability and W is uniformly integrable, then E W_T -> 0
  (`tendsto_integral_of_uniformlyIntegrable`). Uniform integrability is preserved by sums,
  differences, constant multiples and domination, and a uniformly integrable sequence has
  bounded means.
- Sufficient condition: sup_T E|W_T|^r finite for some r > 1 gives uniform integrability
  (`uniformlyIntegrable_of_moment`).
- Scaling by sqrt(T): sqrt(T) Z_T = O_p(1) with Z_T >= 0 gives Z_T -> 0 in probability
  (`tendstoInMeasure_of_rootT_bounded`), used by B3 and (P4).
-/

open MeasureTheory Filter Topology

namespace Bias

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- X_T = O_p(1). Only the upper tail is controlled, so it is applied to nonnegative
sequences such as norms and absolute values. -/
def BoundedInProbability (P : Measure Ω) (X : ℕ → Ω → ℝ) : Prop :=
  ∀ δ > 0, ∃ K : ℝ, ∀ᶠ T in atTop, P.real {ω | K < X T ω} ≤ δ

/-- A nonnegative real sequence that is eventually below every delta > 0 tends to zero. Every
convergence statement in this file is proved through this form. -/
theorem tendsto_zero_of_eventually_le {f : ℕ → ℝ} (h0 : ∀ T, 0 ≤ f T)
    (h : ∀ δ > 0, ∀ᶠ T in atTop, f T ≤ δ) : Tendsto f atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun T => lt_of_lt_of_le ha (h0 T),
    fun a ha => (h (a / 2) (by linarith)).mono fun T hT => by linarith⟩

/-- A measurable f with E|f|^q finite for some q >= 1 is integrable, since |f| <= 1 + |f|^q. -/
theorem integrable_of_rpow_moment {f : Ω → ℝ} (hf : Measurable f) {q : ℝ} (hq : 1 ≤ q)
    (hint : Integrable (fun ω => |f ω| ^ q) P) : Integrable f P := by
  refine Integrable.mono' ((integrable_const 1).add hint) hf.aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  show ‖f ω‖ ≤ 1 + |f ω| ^ q
  rw [Real.norm_eq_abs]
  rcases le_total (|f ω|) 1 with h | h
  · linarith [Real.rpow_nonneg (abs_nonneg (f ω)) q]
  · have : |f ω| ^ (1 : ℝ) ≤ |f ω| ^ q := Real.rpow_le_rpow_of_exponent_le h hq
    rw [Real.rpow_one] at this
    linarith

omit [IsProbabilityMeasure P] in
/-- A measurable f with 0 <= f <= g for an integrable g is integrable, with E f <= E g. -/
theorem integrable_of_nonneg_le {f g : Ω → ℝ} (hf : Measurable f) (hg : Integrable g P)
    (h0 : ∀ ω, 0 ≤ f ω) (hle : ∀ ω, f ω ≤ g ω) :
    Integrable f P ∧ ∫ ω, f ω ∂P ≤ ∫ ω, g ω ∂P := by
  have hi : Integrable f P := hg.mono' hf.aestronglyMeasurable
    (Eventually.of_forall fun ω => by rw [Real.norm_of_nonneg (h0 ω)]; exact hle ω)
  exact ⟨hi, integral_mono hi hg hle⟩

/-- Markov: a nonnegative sequence with sup_T E X_T^q finite, q > 0, is O_p(1). -/
theorem boundedInProbability_of_moment (X : ℕ → Ω → ℝ) (hX0 : ∀ T ω, 0 ≤ X T ω) {q C : ℝ}
    (hq : 0 < q) (hint : ∀ T, Integrable (fun ω => X T ω ^ q) P)
    (hC : ∀ T, ∫ ω, X T ω ^ q ∂P ≤ C) : BoundedInProbability P X := by
  intro δ hδ
  -- K^q = |C| / delta + 1, so P(X_T > K) <= P(X_T^q >= K^q) <= C / K^q <= delta.
  set Kq := |C| / δ + 1 with hKq
  have hKq_pos : 0 < Kq := by positivity
  refine ⟨Kq ^ q⁻¹, Eventually.of_forall fun T => ?_⟩
  have hK0 : 0 ≤ Kq ^ q⁻¹ := Real.rpow_nonneg hKq_pos.le _
  have hsub : {ω | Kq ^ q⁻¹ < X T ω} ⊆ {ω | Kq ≤ X T ω ^ q} := by
    intro ω hω
    have h := Real.rpow_le_rpow hK0 (le_of_lt hω) hq.le
    rwa [Real.rpow_inv_rpow hKq_pos.le hq.ne'] at h
  -- Markov: Kq P(X_T^q >= Kq) <= E X_T^q <= C.
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun ω => Real.rpow_nonneg (hX0 T ω) q) (hint T) Kq
  have hmeas : P.real {ω | Kq ≤ X T ω ^ q} ≤ δ := by
    have h1 : Kq * P.real {ω | Kq ≤ X T ω ^ q} ≤ |C| := le_trans hmarkov ((hC T).trans (le_abs_self C))
    have h2 : |C| ≤ Kq * δ := by rw [hKq]; field_simp; nlinarith [abs_nonneg C]
    nlinarith [measureReal_nonneg (μ := P) (s := {ω | Kq ≤ X T ω ^ q})]
  exact (measureReal_mono hsub).trans hmeas

/-- X_T -> 0 and Y_T -> 0 in probability imply X_T + Y_T -> 0 in probability. -/
theorem tendstoInMeasure_add {X Y : ℕ → Ω → ℝ} (hX : TendstoInMeasure P X atTop 0)
    (hY : TendstoInMeasure P Y atTop 0) :
    TendstoInMeasure P (fun T ω => X T ω + Y T ω) atTop 0 := by
  rw [tendstoInMeasure_iff_measureReal_norm] at hX hY ⊢
  intro ε hε
  -- |X + Y| >= eps forces |X| >= eps/2 or |Y| >= eps/2.
  refine tendsto_zero_of_eventually_le (fun T => measureReal_nonneg) fun δ hδ => ?_
  have hx := (hX (ε / 2) (by linarith)).eventually (gt_mem_nhds (show (0 : ℝ) < δ / 2 by linarith))
  have hy := (hY (ε / 2) (by linarith)).eventually (gt_mem_nhds (show (0 : ℝ) < δ / 2 by linarith))
  filter_upwards [hx, hy] with T hxT hyT
  have hsub : {ω | ε ≤ ‖X T ω + Y T ω - (0 : Ω → ℝ) ω‖}
      ⊆ {ω | ε / 2 ≤ ‖X T ω - (0 : Ω → ℝ) ω‖} ∪ {ω | ε / 2 ≤ ‖Y T ω - (0 : Ω → ℝ) ω‖} := by
    intro ω hω
    simp only [Pi.zero_apply, sub_zero, Real.norm_eq_abs, Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra hc
    push Not at hc
    have := abs_add_le (X T ω) (Y T ω)
    linarith [hc.1, hc.2]
  calc P.real _ ≤ P.real _ := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ δ := by linarith

/-- X_T -> 0 in probability and |Y_T| = O_p(1) imply X_T Y_T -> 0 in probability. -/
theorem tendstoInMeasure_mul_bounded {X Y : ℕ → Ω → ℝ} (hX : TendstoInMeasure P X atTop 0)
    (hY : BoundedInProbability P fun T ω => |Y T ω|) :
    TendstoInMeasure P (fun T ω => X T ω * Y T ω) atTop 0 := by
  rw [tendstoInMeasure_iff_measureReal_norm] at hX ⊢
  intro ε hε
  refine tendsto_zero_of_eventually_le (fun T => measureReal_nonneg) fun δ hδ => ?_
  -- Off {|Y| > K} and {|X| >= eps / K'} with K' = max K 1, |X Y| < (eps / K') K' = eps.
  obtain ⟨K, hK⟩ := hY (δ / 2) (by linarith)
  set K' := max K 1 with hK'
  have hK'pos : 0 < K' := lt_of_lt_of_le one_pos (le_max_right K 1)
  have hx := (hX (ε / K') (by positivity)).eventually
    (gt_mem_nhds (show (0 : ℝ) < δ / 2 by linarith))
  filter_upwards [hK, hx] with T hKT hxT
  have hsub : {ω | ε ≤ ‖X T ω * Y T ω - (0 : Ω → ℝ) ω‖}
      ⊆ {ω | K < |Y T ω|} ∪ {ω | ε / K' ≤ ‖X T ω - (0 : Ω → ℝ) ω‖} := by
    intro ω hω
    simp only [Pi.zero_apply, sub_zero, Real.norm_eq_abs, Set.mem_ofPred_eq, Set.mem_union,
      abs_mul] at hω ⊢
    by_contra hc
    push Not at hc
    have hY' : |Y T ω| ≤ K' := hc.1.trans (le_max_left K 1)
    have hX' : |X T ω| * K' < ε := by
      have := hc.2; rwa [lt_div_iff₀ hK'pos] at this
    nlinarith [abs_nonneg (X T ω), abs_nonneg (Y T ω)]
  calc P.real _ ≤ P.real _ := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ δ := by linarith

/-- X_T <= Y_T everywhere and Y_T = O_p(1) give X_T = O_p(1). -/
theorem boundedInProbability_mono {X Y : ℕ → Ω → ℝ} (hXY : ∀ T ω, X T ω ≤ Y T ω)
    (hY : BoundedInProbability P Y) : BoundedInProbability P X := by
  intro δ hδ
  obtain ⟨K, hK⟩ := hY δ hδ
  refine ⟨K, hK.mono fun T hT => le_trans (measureReal_mono fun ω hω => ?_) hT⟩
  exact lt_of_lt_of_le hω (hXY T ω)

/-! Uniform integrability, used by B3, B7 and B8. -/

/-- The sequence W_T is uniformly integrable: every W_T is integrable and
sup_T E[|W_T| 1{|W_T| >= K}] -> 0 as K -> infinity, written as: for every eps > 0 there is K
with E[|W_T| 1{|W_T| >= K}] <= eps for all T. This is the textbook definition; Mathlib's
`UniformIntegrable W 1 P` is equivalent to it (`uniformlyIntegrable_iff_uniformIntegrable`). The
indicator is applied to the value |W_T(omega)|, so no measurability of W_T beyond integrability
is needed. -/
def UniformlyIntegrable (P : Measure Ω) (W : ℕ → Ω → ℝ) : Prop :=
  (∀ T, Integrable (W T) P) ∧
    ∀ ε > 0, ∃ K : ℝ, ∀ T, ∫ ω, Set.indicator {y : ℝ | K ≤ y} id |W T ω| ∂P ≤ ε

/-- The tail x 1{x >= K} as a function of x is measurable. -/
theorem measurable_tail (K : ℝ) : Measurable (Set.indicator {y : ℝ | K ≤ y} (id : ℝ → ℝ)) :=
  measurable_id.indicator measurableSet_Ici

theorem tail_nonneg (K x : ℝ) (hx : 0 ≤ x) : 0 ≤ Set.indicator {y : ℝ | K ≤ y} id x := by
  by_cases h : K ≤ x
  · rw [Set.indicator_of_mem (show x ∈ {y : ℝ | K ≤ y} from h)]; exact hx
  · rw [Set.indicator_of_notMem (show x ∉ {y : ℝ | K ≤ y} from h)]

theorem tail_le_self (K x : ℝ) (hx : 0 ≤ x) : Set.indicator {y : ℝ | K ≤ y} id x ≤ x := by
  by_cases h : K ≤ x
  · rw [Set.indicator_of_mem (show x ∈ {y : ℝ | K ≤ y} from h)]; rfl
  · rw [Set.indicator_of_notMem (show x ∉ {y : ℝ | K ≤ y} from h)]; exact hx

/-- A larger threshold gives a smaller tail. -/
theorem tail_anti (K K' x : ℝ) (hK : K ≤ K') (hx : 0 ≤ x) :
    Set.indicator {y : ℝ | K' ≤ y} id x ≤ Set.indicator {y : ℝ | K ≤ y} id x := by
  by_cases h : K' ≤ x
  · rw [Set.indicator_of_mem (show x ∈ {y : ℝ | K' ≤ y} from h),
      Set.indicator_of_mem (show x ∈ {y : ℝ | K ≤ y} from hK.trans h)]
  · rw [Set.indicator_of_notMem (show x ∉ {y : ℝ | K' ≤ y} from h)]; exact tail_nonneg K x hx

/-- A larger value gives a larger tail: 0 <= x <= y implies x 1{x >= K} <= y 1{y >= K}. -/
theorem tail_mono (K x y : ℝ) (hxy : x ≤ y) (hy : 0 ≤ y) :
    Set.indicator {z : ℝ | K ≤ z} id x ≤ Set.indicator {z : ℝ | K ≤ z} id y := by
  by_cases h : K ≤ x
  · rw [Set.indicator_of_mem (show x ∈ {z : ℝ | K ≤ z} from h),
      Set.indicator_of_mem (show y ∈ {z : ℝ | K ≤ z} from h.trans hxy)]; exact hxy
  · rw [Set.indicator_of_notMem (show x ∉ {z : ℝ | K ≤ z} from h)]; exact tail_nonneg K y hy

/-- (x + y) 1{x + y >= 2K} <= 2 x 1{x >= K} + 2 y 1{y >= K} for x, y >= 0: if x + y >= 2K,
the larger of x and y is at least K and at least (x + y) / 2. -/
theorem tail_add (K x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Set.indicator {z : ℝ | 2 * K ≤ z} id (x + y)
      ≤ 2 * Set.indicator {z : ℝ | K ≤ z} id x + 2 * Set.indicator {z : ℝ | K ≤ z} id y := by
  have h0x := tail_nonneg K x hx
  have h0y := tail_nonneg K y hy
  by_cases h : 2 * K ≤ x + y
  · rw [Set.indicator_of_mem (show x + y ∈ {z : ℝ | 2 * K ≤ z} from h)]
    rcases le_total y x with hyx | hxy
    · rw [Set.indicator_of_mem (show x ∈ {z : ℝ | K ≤ z} by
        simp only [Set.mem_ofPred_eq]; linarith)]
      simp only [id]; linarith
    · rw [Set.indicator_of_mem (show y ∈ {z : ℝ | K ≤ z} by
        simp only [Set.mem_ofPred_eq]; linarith)]
      simp only [id]; linarith
  · rw [Set.indicator_of_notMem (show x + y ∉ {z : ℝ | 2 * K ≤ z} from h)]; linarith

/-- x 1{x >= K} <= x^r / K^(r-1) for x >= 0, K > 0 and r >= 1. -/
theorem tail_le_rpow (K x r : ℝ) (hK : 0 < K) (hx : 0 ≤ x) (hr : 1 ≤ r) :
    Set.indicator {y : ℝ | K ≤ y} id x ≤ x ^ r / K ^ (r - 1) := by
  have hKr : 0 < K ^ (r - 1) := Real.rpow_pos_of_pos hK _
  by_cases h : K ≤ x
  · rw [Set.indicator_of_mem (show x ∈ {y : ℝ | K ≤ y} from h)]
    have hx0 : 0 < x := lt_of_lt_of_le hK h
    have hpow : K ^ (r - 1) ≤ x ^ (r - 1) := Real.rpow_le_rpow hK.le h (by linarith)
    have hsplit : x ^ r = x * x ^ (r - 1) := by
      rw [Real.rpow_sub_one hx0.ne']; field_simp
    rw [le_div_iff₀ hKr, hsplit]
    simp only [id]
    nlinarith
  · rw [Set.indicator_of_notMem (show x ∉ {y : ℝ | K ≤ y} from h)]; positivity

omit [IsProbabilityMeasure P] in
/-- The tail of an integrable function is integrable. -/
theorem integrable_tail {f : Ω → ℝ} (hf : Integrable f P) (K : ℝ) :
    Integrable (fun ω => Set.indicator {y : ℝ | K ≤ y} id |f ω|) P :=
  hf.abs.mono' ((measurable_tail K).comp_aemeasurable
    (continuous_abs.measurable.comp_aemeasurable
      hf.aestronglyMeasurable.aemeasurable)).aestronglyMeasurable
    (Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (tail_nonneg K _ (abs_nonneg _))]
      exact tail_le_self K _ (abs_nonneg _))

omit [IsProbabilityMeasure P] in
/-- Domination: if |X_T| <= Y_T and Y is uniformly integrable, so is X. -/
theorem uniformlyIntegrable_of_abs_le {X Y : ℕ → Ω → ℝ}
    (hX : ∀ T, AEStronglyMeasurable (X T) P) (hY : UniformlyIntegrable P Y)
    (hle : ∀ T ω, |X T ω| ≤ Y T ω) : UniformlyIntegrable P X := by
  have hXi : ∀ T, Integrable (X T) P := fun T =>
    (hY.1 T).mono' (hX T) (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hle T ω)
  refine ⟨hXi, fun ε hε => ?_⟩
  obtain ⟨K, hK⟩ := hY.2 ε hε
  refine ⟨K, fun T => (integral_mono (integrable_tail (hXi T) K) (integrable_tail (hY.1 T) K)
    fun ω => tail_mono K _ _ ((hle T ω).trans (le_abs_self _)) (abs_nonneg _)).trans (hK T)⟩

omit [IsProbabilityMeasure P] in
/-- |W| is uniformly integrable when W is. -/
theorem UniformlyIntegrable.abs {W : ℕ → Ω → ℝ} (h : UniformlyIntegrable P W) :
    UniformlyIntegrable P fun T ω => |W T ω| :=
  ⟨fun T => (h.1 T).abs, fun ε hε => by
    obtain ⟨K, hK⟩ := h.2 ε hε
    exact ⟨K, fun T => by simpa only [abs_abs] using hK T⟩⟩

omit [IsProbabilityMeasure P] in
/-- The sum of two uniformly integrable sequences is uniformly integrable. -/
theorem uniformlyIntegrable_add {X Y : ℕ → Ω → ℝ} (hX : UniformlyIntegrable P X)
    (hY : UniformlyIntegrable P Y) : UniformlyIntegrable P fun T ω => X T ω + Y T ω := by
  refine ⟨fun T => (hX.1 T).add (hY.1 T), fun ε hε => ?_⟩
  obtain ⟨K1, h1⟩ := hX.2 (ε / 4) (by linarith)
  obtain ⟨K2, h2⟩ := hY.2 (ε / 4) (by linarith)
  -- Threshold 2 max(K1, K2): |X + Y| 1{.} <= 2 |X| 1{|X| >= K1} + 2 |Y| 1{|Y| >= K2}.
  refine ⟨2 * max K1 K2, fun T => ?_⟩
  have hpt : ∀ ω, Set.indicator {y : ℝ | 2 * max K1 K2 ≤ y} id |X T ω + Y T ω|
      ≤ 2 * Set.indicator {y : ℝ | K1 ≤ y} id |X T ω|
        + 2 * Set.indicator {y : ℝ | K2 ≤ y} id |Y T ω| := fun ω => by
    refine (tail_mono _ _ _ (abs_add_le _ _) (by positivity)).trans
      ((tail_add _ _ _ (abs_nonneg _) (abs_nonneg _)).trans ?_)
    have a1 := tail_anti K1 (max K1 K2) (|X T ω|) (le_max_left _ _) (abs_nonneg _)
    have a2 := tail_anti K2 (max K1 K2) (|Y T ω|) (le_max_right _ _) (abs_nonneg _)
    linarith
  have hi1 := (integrable_tail (hX.1 T) K1).const_mul 2
  have hi2 := (integrable_tail (hY.1 T) K2).const_mul 2
  have hsum : ∫ ω, (2 * Set.indicator {y : ℝ | K1 ≤ y} id |X T ω|
      + 2 * Set.indicator {y : ℝ | K2 ≤ y} id |Y T ω|) ∂P
      = 2 * ∫ ω, Set.indicator {y : ℝ | K1 ≤ y} id |X T ω| ∂P
        + 2 * ∫ ω, Set.indicator {y : ℝ | K2 ≤ y} id |Y T ω| ∂P := by
    rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul]
  refine (integral_mono (integrable_tail ((hX.1 T).add (hY.1 T)) _) (hi1.add hi2) hpt).trans
    (le_of_eq_of_le hsum ?_)
  linarith [h1 T, h2 T]

/-- A constant sequence is uniformly integrable. -/
theorem uniformlyIntegrable_const (c : ℝ) : UniformlyIntegrable P fun (_ : ℕ) (_ : Ω) => c := by
  refine ⟨fun T => integrable_const c, fun ε hε => ⟨|c| + 1, fun T => ?_⟩⟩
  have h0 : Set.indicator {y : ℝ | |c| + 1 ≤ y} id |c| = 0 :=
    Set.indicator_of_notMem (show |c| ∉ {y : ℝ | |c| + 1 ≤ y} by simp) _
  simp only [h0, integral_zero]
  exact hε.le

omit [IsProbabilityMeasure P] in
/-- The difference of two uniformly integrable sequences is uniformly integrable. -/
theorem uniformlyIntegrable_sub {X Y : ℕ → Ω → ℝ} (hX : UniformlyIntegrable P X)
    (hY : UniformlyIntegrable P Y) : UniformlyIntegrable P fun T ω => X T ω - Y T ω :=
  uniformlyIntegrable_of_abs_le (fun T => ((hX.1 T).sub (hY.1 T)).aestronglyMeasurable)
    (uniformlyIntegrable_add hX.abs hY.abs) fun _ _ => abs_sub _ _

/-- c W is uniformly integrable when W is, for any constant c: |c W| <= n |W| with n the
ceiling of |c|, and n |W| is a sum of n uniformly integrable sequences. -/
theorem UniformlyIntegrable.const_mul {W : ℕ → Ω → ℝ} (h : UniformlyIntegrable P W) (c : ℝ) :
    UniformlyIntegrable P fun T ω => c * W T ω := by
  have hn : ∀ n : ℕ, UniformlyIntegrable P fun T ω => (n : ℝ) * |W T ω| := by
    intro n
    induction n with
    | zero => simpa using uniformlyIntegrable_const (P := P) 0
    | succ n ih =>
      have heq : (fun T ω => ((n + 1 : ℕ) : ℝ) * |W T ω|)
          = fun T ω => (n : ℝ) * |W T ω| + |W T ω| := by
        funext T ω; push_cast; ring
      rw [heq]
      exact uniformlyIntegrable_add ih h.abs
  refine uniformlyIntegrable_of_abs_le (fun T => ((h.1 T).const_mul c).aestronglyMeasurable)
    (hn ⌈|c|⌉₊) fun T ω => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (abs_nonneg _)

/-- A uniformly integrable sequence has bounded means: E|W_T| <= C for all T. -/
theorem UniformlyIntegrable.integral_abs_le {W : ℕ → Ω → ℝ} (h : UniformlyIntegrable P W) :
    ∃ C, ∀ T, ∫ ω, |W T ω| ∂P ≤ C := by
  obtain ⟨K, hK⟩ := h.2 1 one_pos
  refine ⟨max K 0 + 1, fun T => ?_⟩
  -- |W| <= max(K, 0) + |W| 1{|W| >= K}.
  have hpt : ∀ ω, |W T ω| ≤ max K 0 + Set.indicator {y : ℝ | K ≤ y} id |W T ω| := fun ω => by
    by_cases hk : K ≤ |W T ω|
    · rw [Set.indicator_of_mem (show |W T ω| ∈ {y : ℝ | K ≤ y} from hk)]
      simp only [id]; linarith [le_max_right K 0]
    · rw [Set.indicator_of_notMem (show |W T ω| ∉ {y : ℝ | K ≤ y} from hk)]
      push Not at hk; linarith [le_max_left K 0]
  have hti := integrable_tail (h.1 T) K
  have hsum : ∫ ω, (max K 0 + Set.indicator {y : ℝ | K ≤ y} id |W T ω|) ∂P
      = max K 0 + ∫ ω, Set.indicator {y : ℝ | K ≤ y} id |W T ω| ∂P := by
    rw [integral_add (integrable_const _) hti]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  refine (integral_mono (h.1 T).abs ((integrable_const _).add hti) hpt).trans
    (le_of_eq_of_le hsum ?_)
  linarith [hK T]

/-- A nonnegative uniformly integrable sequence is O_p(1) (Markov with its bounded mean). -/
theorem UniformlyIntegrable.boundedInProbability {X : ℕ → Ω → ℝ} (h : UniformlyIntegrable P X)
    (h0 : ∀ T ω, 0 ≤ X T ω) : BoundedInProbability P X := by
  obtain ⟨C, hC⟩ := h.integral_abs_le
  refine boundedInProbability_of_moment X h0 (C := C) one_pos (fun T => by simpa using h.1 T)
    fun T => ?_
  simp only [Real.rpow_one]
  refine le_trans (le_of_eq ?_) (hC T)
  exact integral_congr_ae (Eventually.of_forall fun ω => (abs_of_nonneg (h0 T ω)).symm)

/-- Vitali's convergence theorem in the form the bias results use: if W_T -> 0 in probability
and W is uniformly integrable, then E W_T -> 0. -/
theorem tendsto_integral_of_uniformlyIntegrable {W : ℕ → Ω → ℝ} (hW : ∀ T, Measurable (W T))
    (hui : UniformlyIntegrable P W) (hconv : TendstoInMeasure P W atTop 0) :
    Tendsto (fun T => ∫ ω, W T ω ∂P) atTop (𝓝 0) := by
  -- It suffices that E|W_T| -> 0.
  suffices habs : Tendsto (fun T => ∫ ω, |W T ω| ∂P) atTop (𝓝 0) by
    refine squeeze_zero_norm (fun T => ?_) habs
    simpa [Real.norm_eq_abs] using abs_integral_le_integral_abs
  rw [tendstoInMeasure_iff_measureReal_norm] at hconv
  refine tendsto_zero_of_eventually_le (fun T => integral_nonneg fun ω => abs_nonneg _)
    fun δ hδ => ?_
  -- |W| <= eta + K 1{|W| >= eta} + |W| 1{|W| >= K}, with eta = delta/3, K >= 1 chosen so that
  -- the last term has mean at most delta/3, and T large so that K P(|W_T| >= eta) <= delta/3.
  set η := δ / 3 with hη
  obtain ⟨K0, hK0⟩ := hui.2 (δ / 3) (by positivity)
  set K := max K0 1 with hK
  have hKpos : 0 < K := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hev := (hconv η (by positivity)).eventually
    (gt_mem_nhds (show (0 : ℝ) < δ / (3 * K) by positivity))
  filter_upwards [hev] with T hT
  have hset : MeasurableSet {ω | η ≤ |W T ω|} :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp (hW T))
  have hpt : ∀ ω, |W T ω| ≤ η + {ω | η ≤ |W T ω|}.indicator (fun _ => K) ω
      + Set.indicator {y : ℝ | K0 ≤ y} id |W T ω| := fun ω => by
    have htail := tail_anti K0 K (|W T ω|) (le_max_left _ _) (abs_nonneg _)
    by_cases hk : K ≤ |W T ω|
    · have h1 : Set.indicator {y : ℝ | K ≤ y} id |W T ω| = |W T ω| :=
        Set.indicator_of_mem (show |W T ω| ∈ {y : ℝ | K ≤ y} from hk) _
      have h2 : 0 ≤ {ω | η ≤ |W T ω|}.indicator (fun _ => K) ω :=
        Set.indicator_nonneg (fun _ _ => hKpos.le) _
      linarith
    · push Not at hk
      by_cases he : η ≤ |W T ω|
      · rw [Set.indicator_of_mem (show ω ∈ {ω | η ≤ |W T ω|} from he)]
        linarith [tail_nonneg K0 (|W T ω|) (abs_nonneg _)]
      · rw [Set.indicator_of_notMem (show ω ∉ {ω | η ≤ |W T ω|} from he)]
        push Not at he
        linarith [tail_nonneg K0 (|W T ω|) (abs_nonneg _)]
  have hind : Integrable ({ω | η ≤ |W T ω|}.indicator fun _ => K) P :=
    (integrable_const K).indicator hset
  have hti := integrable_tail (hui.1 T) K0
  have hsum : ∫ ω, (η + {ω | η ≤ |W T ω|}.indicator (fun _ => K) ω
      + Set.indicator {y : ℝ | K0 ≤ y} id |W T ω|) ∂P
      = η + P.real {ω | η ≤ |W T ω|} * K + ∫ ω, Set.indicator {y : ℝ | K0 ≤ y} id |W T ω| ∂P := by
    have h1 : Integrable (fun ω => η + {ω | η ≤ |W T ω|}.indicator (fun _ => K) ω) P :=
      (integrable_const η).add hind
    rw [integral_add h1 hti, integral_add (integrable_const η) hind,
      integral_const, integral_indicator_const K hset]
    simp only [probReal_univ, smul_eq_mul, one_mul]
  have hbound := (integral_mono (hui.1 T).abs (((integrable_const η).add hind).add hti) hpt).trans
    (le_of_eq hsum)
  have hset' : P.real {ω | η ≤ |W T ω|} * K ≤ δ / 3 := by
    have h := hT
    simp only [Pi.zero_apply, sub_zero, Real.norm_eq_abs] at h
    rw [lt_div_iff₀ (by positivity)] at h
    linarith
  linarith [hK0 T]

/-- Sufficient condition (de la Vallee-Poussin with a power): sup_T E|W_T|^r <= C for some
r > 1 makes W uniformly integrable, since |W| 1{|W| >= K} <= |W|^r / K^(r-1). -/
theorem uniformlyIntegrable_of_moment {W : ℕ → Ω → ℝ} (hW : ∀ T, Measurable (W T)) {r C : ℝ}
    (hr : 1 < r) (hint : ∀ T, Integrable (fun ω => |W T ω| ^ r) P)
    (hC : ∀ T, ∫ ω, |W T ω| ^ r ∂P ≤ C) : UniformlyIntegrable P W := by
  refine ⟨fun T => integrable_of_rpow_moment (hW T) hr.le (hint T), fun ε hε => ?_⟩
  -- K^(r-1) = |C| / eps + 1, so E|W|^r / K^(r-1) <= eps.
  set Kr := |C| / ε + 1 with hKr
  have hKr_pos : 0 < Kr := by positivity
  set K := Kr ^ (r - 1)⁻¹ with hKdef
  have hK : 0 < K := Real.rpow_pos_of_pos hKr_pos _
  have hKpow : K ^ (r - 1) = Kr := Real.rpow_inv_rpow hKr_pos.le (by linarith)
  refine ⟨K, fun T => ?_⟩
  have hb := (hint T).div_const (K ^ (r - 1))
  refine (integral_mono (integrable_tail (integrable_of_rpow_moment (hW T) hr.le (hint T)) K) hb
    fun ω => tail_le_rpow K _ r hK (abs_nonneg _) hr.le).trans ?_
  rw [integral_div, hKpow, div_le_iff₀ hKr_pos, hKr]
  have := (hC T).trans (le_abs_self C)
  field_simp
  nlinarith [abs_nonneg C]

/-- If 0 <= X_T <= Y_T outside events A_T with P(A_T) -> 0, and Y_T -> 0 in probability, then
X_T -> 0 in probability. -/
theorem tendstoInMeasure_of_le_off {X Y : ℕ → Ω → ℝ} (A : ℕ → Set Ω)
    (hA : Tendsto (fun T => P.real (A T)) atTop (𝓝 0)) (hX0 : ∀ T ω, 0 ≤ X T ω)
    (hXY : ∀ T ω, ω ∉ A T → X T ω ≤ Y T ω) (hY : TendstoInMeasure P Y atTop 0) :
    TendstoInMeasure P X atTop 0 := by
  rw [tendstoInMeasure_iff_measureReal_norm] at hY ⊢
  intro ε hε
  refine tendsto_zero_of_eventually_le (fun T => measureReal_nonneg) fun δ hδ => ?_
  filter_upwards [(hY ε hε).eventually (gt_mem_nhds (show (0 : ℝ) < δ / 2 by linarith)),
    hA.eventually (gt_mem_nhds (show (0 : ℝ) < δ / 2 by linarith))] with T hYT hAT
  have hsub : {ω | ε ≤ ‖X T ω - (0 : Ω → ℝ) ω‖}
      ⊆ {ω | ε ≤ ‖Y T ω - (0 : Ω → ℝ) ω‖} ∪ A T := by
    intro ω hω
    by_cases h : ω ∈ A T
    · exact Or.inr h
    · left
      simp only [Pi.zero_apply, sub_zero, Real.norm_eq_abs, Set.mem_ofPred_eq] at hω ⊢
      rw [abs_of_nonneg (hX0 T ω)] at hω
      exact hω.trans ((hXY T ω h).trans (le_abs_self _))
  calc P.real _ ≤ P.real _ := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ δ := by linarith

/-- X_T -> 0 in probability implies |X_T| = O_p(1). -/
theorem boundedInProbability_of_tendstoInMeasure {X : ℕ → Ω → ℝ}
    (hX : TendstoInMeasure P X atTop 0) : BoundedInProbability P fun T ω => |X T ω| := by
  rw [tendstoInMeasure_iff_measureReal_norm] at hX
  intro δ hδ
  refine ⟨1, ((hX 1 one_pos).eventually (gt_mem_nhds hδ)).mono fun T hT => ?_⟩
  refine le_trans (measureReal_mono fun ω hω => ?_) hT.le
  simp only [Pi.zero_apply, sub_zero, Real.norm_eq_abs, Set.mem_ofPred_eq] at hω ⊢
  exact hω.le

/-! Arithmetic of O_p(1), used by the stochastic expansions of B1 and B3. -/

/-- If X_T <= Y_T outside events A_T with P(A_T) -> 0, and Y_T = O_p(1), then X_T = O_p(1).
The bounds of B1 and B3 hold only when betahat is in the ball where the Taylor bound applies;
the A_T are the events where it is not. -/
theorem boundedInProbability_of_le_off {X Y : ℕ → Ω → ℝ} (A : ℕ → Set Ω)
    (hA : Tendsto (fun T => P.real (A T)) atTop (𝓝 0))
    (hXY : ∀ T ω, ω ∉ A T → X T ω ≤ Y T ω) (hY : BoundedInProbability P Y) :
    BoundedInProbability P X := by
  intro δ hδ
  obtain ⟨K, hK⟩ := hY (δ / 2) (by linarith)
  refine ⟨K, ?_⟩
  filter_upwards [hK, hA.eventually (gt_mem_nhds (show (0 : ℝ) < δ / 2 by linarith))]
    with T hKT hAT
  have hsub : {ω | K < X T ω} ⊆ {ω | K < Y T ω} ∪ A T := by
    intro ω hω
    by_cases h : ω ∈ A T
    · exact Or.inr h
    · exact Or.inl (lt_of_lt_of_le hω (hXY T ω h))
  calc P.real {ω | K < X T ω} ≤ P.real ({ω | K < Y T ω} ∪ A T) := measureReal_mono hsub
    _ ≤ P.real {ω | K < Y T ω} + P.real (A T) := measureReal_union_le _ _
    _ ≤ δ := by linarith

omit [IsProbabilityMeasure P] in
/-- A sequence bounded by a constant is O_p(1). -/
theorem boundedInProbability_const_le {X : ℕ → Ω → ℝ} (c : ℝ) (hX : ∀ T ω, X T ω ≤ c) :
    BoundedInProbability P X := by
  intro δ hδ
  refine ⟨c, Eventually.of_forall fun T => ?_⟩
  have : {ω | c < X T ω} = ∅ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]; exact hX T ω
  rw [this, measureReal_empty]
  exact hδ.le

/-- O_p(1) + O_p(1) = O_p(1). -/
theorem boundedInProbability_add {X Y : ℕ → Ω → ℝ} (hX : BoundedInProbability P X)
    (hY : BoundedInProbability P Y) : BoundedInProbability P fun T ω => X T ω + Y T ω := by
  intro δ hδ
  obtain ⟨K1, h1⟩ := hX (δ / 2) (by linarith)
  obtain ⟨K2, h2⟩ := hY (δ / 2) (by linarith)
  refine ⟨K1 + K2, ?_⟩
  filter_upwards [h1, h2] with T hT1 hT2
  have hsub : {ω | K1 + K2 < X T ω + Y T ω} ⊆ {ω | K1 < X T ω} ∪ {ω | K2 < Y T ω} := by
    intro ω hω
    by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hc hω
    linarith
  calc _ ≤ P.real ({ω | K1 < X T ω} ∪ {ω | K2 < Y T ω}) := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ δ := by linarith

/-- O_p(1) O_p(1) = O_p(1) when Y is nonnegative. -/
theorem boundedInProbability_mul {X Y : ℕ → Ω → ℝ}
    (hY0 : ∀ T ω, 0 ≤ Y T ω) (hX : BoundedInProbability P X)
    (hY : BoundedInProbability P Y) : BoundedInProbability P fun T ω => X T ω * Y T ω := by
  intro δ hδ
  obtain ⟨K1, h1⟩ := hX (δ / 2) (by linarith)
  obtain ⟨K2, h2⟩ := hY (δ / 2) (by linarith)
  -- Off {X > K1} and {Y > K2}, X Y <= max(K1, 0) max(K2, 0).
  refine ⟨max K1 0 * max K2 0, ?_⟩
  filter_upwards [h1, h2] with T hT1 hT2
  have hsub : {ω | max K1 0 * max K2 0 < X T ω * Y T ω}
      ⊆ {ω | K1 < X T ω} ∪ {ω | K2 < Y T ω} := by
    intro ω hω
    by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hc hω
    have := mul_le_mul (hc.1.trans (le_max_left K1 0)) (hc.2.trans (le_max_left K2 0))
      (hY0 T ω) (le_max_right K1 0)
    linarith
  calc _ ≤ P.real ({ω | K1 < X T ω} ∪ {ω | K2 < Y T ω}) := measureReal_mono hsub
    _ ≤ _ := measureReal_union_le _ _
    _ ≤ δ := by linarith

/-- If a_T Z_T = O_p(1) and a_T -> infinity, then P(Z_T >= eps) -> 0 for every
eps > 0. With a_T = sqrt(T) this turns sqrt(T) ||betahat - beta_0|| = O_p(1) into
betahat -> beta_0, and T^(3/2) |r_T| = O_p(1) into T r_T -> 0, in probability. -/
theorem tendsto_prob_ge_of_scaled_bounded {Z : ℕ → Ω → ℝ} (a : ℕ → ℝ)
    (ha : Tendsto a atTop atTop)
    (hb : BoundedInProbability P fun T ω => a T * Z T ω) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun T => P.real {ω | ε ≤ Z T ω}) atTop (𝓝 0) := by
  refine tendsto_zero_of_eventually_le (fun T => measureReal_nonneg) fun δ hδ => ?_
  obtain ⟨K, hK⟩ := hb δ hδ
  filter_upwards [hK, ha.eventually_gt_atTop (max (K / ε) 0)] with T hKT haT
  have ha0 : 0 < a T := lt_of_le_of_lt (le_max_right _ _) haT
  -- For a_T > K / eps, Z_T >= eps implies a_T Z_T >= a_T eps > K.
  have hsub : {ω | ε ≤ Z T ω} ⊆ {ω | K < a T * Z T ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have h1 : K < a T * ε := by
      have := (le_max_left (K / ε) 0).trans_lt haT
      rwa [div_lt_iff₀ hε] at this
    nlinarith
  exact (measureReal_mono hsub).trans hKT

/-! Scaling by sqrt(T). -/

/-- s = sqrt(T) for a natural number T is either 0 or at least 1. -/
theorem sqrt_nat_cases (T : ℕ) : Real.sqrt T = 0 ∨ 1 ≤ Real.sqrt T := by
  rcases Nat.eq_zero_or_pos T with h | h
  · left; simp [h]
  · right; rw [Real.one_le_sqrt]; exact_mod_cast h

/-- sqrt(T) -> infinity along the natural numbers. -/
theorem tendsto_sqrt_nat : Tendsto (fun T : ℕ => Real.sqrt T) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

/-- sqrt(T) Z_T = O_p(1) with Z_T >= 0 implies Z_T -> 0 in probability. -/
theorem tendstoInMeasure_of_rootT_bounded {Z : ℕ → Ω → ℝ} (hZ0 : ∀ T ω, 0 ≤ Z T ω)
    (hZ : BoundedInProbability P fun (T : ℕ) ω => Real.sqrt T * Z T ω) :
    TendstoInMeasure P Z atTop 0 := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  refine (tendsto_prob_ge_of_scaled_bounded (fun T => Real.sqrt T) tendsto_sqrt_nat hZ
    hε).congr fun T => ?_
  congr 1; ext ω
  simp only [Pi.zero_apply, sub_zero, Real.norm_eq_abs, Set.mem_ofPred_eq]
  rw [abs_of_nonneg (hZ0 T ω)]

end Bias
