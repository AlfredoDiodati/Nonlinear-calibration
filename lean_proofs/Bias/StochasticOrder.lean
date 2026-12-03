import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
Stochastic orders used by B7 and B9 of docs/new_theory_for_validation.md. Nothing here is
specific to the model; Mathlib has convergence in probability (`TendstoInMeasure`) but no
notion of a sequence bounded in probability, so it is defined here.

All sequences are indexed by the sample length T and live on one probability space.
- `BoundedInProbability P X` is X_T = O_p(1): for every delta > 0 there is K with
  P(X_T > K) <= delta for all large T.
- X_T -> 0 in probability is Mathlib's `TendstoInMeasure P X atTop 0`, that is
  P(|X_T| >= eps) -> 0 for every eps > 0.
-/

open MeasureTheory Filter Topology

namespace Bias

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- X_T = O_p(1). Applied to nonnegative sequences such as norms. -/
def BoundedInProbability (P : Measure Ω) (X : ℕ → Ω → ℝ) : Prop :=
  ∀ δ > 0, ∃ K : ℝ, ∀ᶠ T in atTop, P.real {ω | K < X T ω} ≤ δ

/-- A nonnegative real sequence that is eventually below every delta > 0 tends to zero. -/
theorem tendsto_zero_of_eventually_le {f : ℕ → ℝ} (h0 : ∀ T, 0 ≤ f T)
    (h : ∀ δ > 0, ∀ᶠ T in atTop, f T ≤ δ) : Tendsto f atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun T => lt_of_lt_of_le ha (h0 T),
    fun a ha => (h (a / 2) (by linarith)).mono fun T hT => by linarith⟩

/-- (a + b)^r <= 2^r (a^r + b^r) for a, b >= 0 and r >= 0. -/
theorem rpow_add_le_two_rpow (a b r : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) :
    (a + b) ^ r ≤ 2 ^ r * (a ^ r + b ^ r) := by
  -- a + b <= 2 max(a, b), and max(a, b)^r is one of a^r, b^r.
  have hmax : a + b ≤ 2 * max a b := by
    rcases le_total a b with h | h <;> simp [h] <;> linarith
  calc (a + b) ^ r ≤ (2 * max a b) ^ r :=
        Real.rpow_le_rpow (by positivity) hmax hr
    _ = 2 ^ r * (max a b) ^ r := Real.mul_rpow (by norm_num) (le_max_of_le_left ha)
    _ ≤ 2 ^ r * (a ^ r + b ^ r) := by
        gcongr
        rcases le_total a b with h | h
        · rw [max_eq_right h]; linarith [Real.rpow_nonneg ha r]
        · rw [max_eq_left h]; linarith [Real.rpow_nonneg hb r]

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

/-- x <= eta + M 1{x >= eta} + x^r / M^(r-1) for x >= 0, eta >= 0, M > 0 and r >= 1: the
pointwise bound behind the uniform-integrability argument below. -/
theorem le_truncation_bound (x η M r : ℝ) (hx : 0 ≤ x) (hη : 0 ≤ η) (hM : 0 < M)
    (hr : 1 ≤ r) :
    x ≤ η + ({y : ℝ | η ≤ y}.indicator (fun _ => M) x) + x ^ r / M ^ (r - 1) := by
  have htail : 0 ≤ x ^ r / M ^ (r - 1) := by positivity
  by_cases hxη : η ≤ x
  · rw [Set.indicator_of_mem (show x ∈ {y : ℝ | η ≤ y} from hxη)]
    by_cases hxM : x < M
    · linarith
    · -- x >= M: x^r = x * x^(r-1) >= x * M^(r-1).
      push Not at hxM
      have hx0 : 0 < x := lt_of_lt_of_le hM hxM
      have hpow : M ^ (r - 1) ≤ x ^ (r - 1) :=
        Real.rpow_le_rpow hM.le hxM (by linarith)
      have hsplit : x ^ r = x * x ^ (r - 1) := by
        rw [Real.rpow_sub_one hx0.ne']; field_simp
      have hMr : 0 < M ^ (r - 1) := Real.rpow_pos_of_pos hM _
      have : x ≤ x ^ r / M ^ (r - 1) := by
        rw [le_div_iff₀ hMr, hsplit]; nlinarith
      linarith
  · rw [Set.indicator_of_notMem (show x ∉ {y : ℝ | η ≤ y} from hxη)]
    push Not at hxη
    linarith

/-- Uniform integrability step (Vitali): if W_T -> 0 in probability and sup_T E|W_T|^r is
finite for some r > 1, then E W_T -> 0. -/
theorem tendsto_integral_of_tendstoInMeasure {W : ℕ → Ω → ℝ} (hW : ∀ T, Measurable (W T))
    (hconv : TendstoInMeasure P W atTop 0) {r C : ℝ} (hr : 1 < r)
    (hint : ∀ T, Integrable (fun ω => |W T ω| ^ r) P) (hC : ∀ T, ∫ ω, |W T ω| ^ r ∂P ≤ C) :
    Tendsto (fun T => ∫ ω, W T ω ∂P) atTop (𝓝 0) := by
  have hWi : ∀ T, Integrable (W T) P := fun T => integrable_of_rpow_moment (hW T) hr.le (hint T)
  -- It suffices that E|W_T| -> 0.
  suffices habs : Tendsto (fun T => ∫ ω, |W T ω| ∂P) atTop (𝓝 0) by
    refine squeeze_zero_norm (fun T => ?_) habs
    simpa [Real.norm_eq_abs] using abs_integral_le_integral_abs
  rw [tendstoInMeasure_iff_measureReal_norm] at hconv
  refine tendsto_zero_of_eventually_le (fun T => integral_nonneg fun ω => abs_nonneg _)
    fun δ hδ => ?_
  -- E|W| <= eta + M P(|W| >= eta) + E|W|^r / M^(r-1); take eta = delta/3, M with
  -- C / M^(r-1) <= delta/3, then T large so that M P(|W_T| >= eta) <= delta/3.
  set η := δ / 3 with hη
  set Mr := 3 * |C| / δ + 1 with hMr
  have hMr_pos : 0 < Mr := by positivity
  set M := Mr ^ (r - 1)⁻¹ with hMdef
  have hM : 0 < M := Real.rpow_pos_of_pos hMr_pos _
  have hMpow : M ^ (r - 1) = Mr := Real.rpow_inv_rpow hMr_pos.le (by linarith)
  have hev := (hconv η (by positivity)).eventually
    (gt_mem_nhds (show (0 : ℝ) < δ / (3 * M) by positivity))
  filter_upwards [hev] with T hT
  have hset : MeasurableSet {ω | η ≤ |W T ω|} :=
    measurableSet_le measurable_const (continuous_abs.measurable.comp (hW T))
  -- The truncation term as a function of omega: M on the event {|W_T| >= eta}.
  have hfun : (fun ω => {y : ℝ | η ≤ y}.indicator (fun _ => M) (|W T ω|))
      = {ω | η ≤ |W T ω|}.indicator (fun _ => M) := by
    ext ω; simp [Set.indicator]
  have hind : Integrable (fun ω => {y : ℝ | η ≤ y}.indicator (fun _ => M) (|W T ω|)) P := by
    rw [hfun]; exact (integrable_const M).indicator hset
  have hηind : Integrable (fun ω => η + {y : ℝ | η ≤ y}.indicator (fun _ => M) (|W T ω|)) P :=
    (integrable_const η).add hind
  have htailint : Integrable (fun ω => |W T ω| ^ r / M ^ (r - 1)) P := (hint T).div_const _
  have hbound : ∫ ω, |W T ω| ∂P ≤ ∫ ω, (η + {y : ℝ | η ≤ y}.indicator (fun _ => M) (|W T ω|)
      + |W T ω| ^ r / M ^ (r - 1)) ∂P :=
    integral_mono (hWi T).abs (hηind.add htailint)
      (fun ω => le_truncation_bound (|W T ω|) η M r (abs_nonneg _) (by positivity) hM hr.le)
  have hindval : ∫ ω, {y : ℝ | η ≤ y}.indicator (fun _ => M) (|W T ω|) ∂P
      = P.real {ω | η ≤ |W T ω|} * M := by
    rw [hfun, integral_indicator_const M hset, smul_eq_mul]
  rw [integral_add hηind htailint, integral_add (integrable_const η) hind, integral_const,
    hindval, integral_div, hMpow] at hbound
  simp only [probReal_univ, smul_eq_mul, one_mul] at hbound
  have hset' : P.real {ω | η ≤ |W T ω|} * M ≤ δ / 3 := by
    have h := hT
    simp only [Pi.zero_apply, sub_zero, Real.norm_eq_abs] at h
    rw [lt_div_iff₀ (by positivity)] at h
    linarith
  have htail : (∫ ω, |W T ω| ^ r ∂P) / Mr ≤ δ / 3 := by
    rw [div_le_iff₀ hMr_pos, hMr]
    have := (hC T).trans (le_abs_self C)
    field_simp
    nlinarith [abs_nonneg C]
  linarith

end Bias
