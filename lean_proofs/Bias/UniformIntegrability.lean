import Bias.StochasticOrder
import Mathlib.MeasureTheory.Function.UniformIntegrable

/-!
The definition of uniform integrability used by B3, B7 and B8 (`UniformlyIntegrable` in
`Bias/StochasticOrder.lean`) is Mathlib's `UniformIntegrable W 1 P`: every W_T is integrable
and sup_T E[|W_T| 1{|W_T| >= K}] -> 0 as K -> infinity. Mathlib's definition is stated with
Lp seminorms in extended nonnegative reals; `uniformIntegrable_iff` there turns it into the
truncation form, and the theorem below translates that form to integrals of real functions.
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace Bias

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- For an integrable f and C >= 0, the L1 norm of f 1{|f| >= C} is E[|f| 1{|f| >= C}]. -/
theorem eLpNorm_one_tail {f : Ω → ℝ} (hf : Integrable f P) (C : ℝ≥0) :
    eLpNorm ({x | C ≤ ‖f x‖₊}.indicator f) 1 P
      = ENNReal.ofReal (∫ ω, Set.indicator {y : ℝ | (C : ℝ) ≤ y} id |f ω| ∂P) := by
  -- The indicator is a measurable function of f, and its absolute value is the tail of |f|.
  have hpt : ∀ ω, |{x | C ≤ ‖f x‖₊}.indicator f ω|
      = Set.indicator {y : ℝ | (C : ℝ) ≤ y} id |f ω| :=
    fun ω => by
      by_cases h : (C : ℝ) ≤ |f ω|
      · have h' : C ≤ ‖f ω‖₊ := by
          rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs]; exact h
        rw [Set.indicator_of_mem (show ω ∈ {x | C ≤ ‖f x‖₊} from h'),
          Set.indicator_of_mem (show |f ω| ∈ {y : ℝ | (C : ℝ) ≤ y} from h)]
        rfl
      · have h' : ¬ C ≤ ‖f ω‖₊ := by
          rw [← NNReal.coe_le_coe, coe_nnnorm, Real.norm_eq_abs]; exact h
        rw [Set.indicator_of_notMem (show ω ∉ {x | C ≤ ‖f x‖₊} from h'),
          Set.indicator_of_notMem (show |f ω| ∉ {y : ℝ | (C : ℝ) ≤ y} from h), abs_zero]
  have hcomp : {x | C ≤ ‖f x‖₊}.indicator f
      = {y : ℝ | C ≤ ‖y‖₊}.indicator (id : ℝ → ℝ) ∘ f := by
    ext ω; simp [Set.indicator_apply]
  have hmeas : Measurable ({y : ℝ | C ≤ ‖y‖₊}.indicator (id : ℝ → ℝ)) :=
    measurable_id.indicator (measurableSet_le measurable_const measurable_nnnorm)
  have hae : AEStronglyMeasurable ({x | C ≤ ‖f x‖₊}.indicator f) P := by
    rw [hcomp]; exact (hmeas.comp_aemeasurable hf.aemeasurable).aestronglyMeasurable
  rw [eLpNorm_one_eq_lintegral_eNorm hae, ofReal_integral_eq_lintegral_ofReal
    (integrable_tail hf C) (Eventually.of_forall fun ω => tail_nonneg _ _ (abs_nonneg _))]
  refine lintegral_congr fun ω => ?_
  rw [Real.eNorm_eq_ofReal_abs, hpt]

/-- `UniformlyIntegrable P W` is Mathlib's `UniformIntegrable W 1 P`. -/
theorem uniformlyIntegrable_iff_uniformIntegrable {W : ℕ → Ω → ℝ} :
    UniformlyIntegrable P W ↔ UniformIntegrable W 1 P := by
  rw [uniformIntegrable_iff le_rfl ENNReal.one_ne_top]
  constructor
  · intro h
    refine ⟨fun T => (h.1 T).aestronglyMeasurable, fun ε hε => ?_⟩
    rcases eq_or_ne ε ⊤ with htop | htop
    · exact ⟨0, fun T => htop ▸ le_top⟩
    obtain ⟨K, hK⟩ := h.2 ε.toReal (ENNReal.toReal_pos hε.ne' htop)
    refine ⟨K.toNNReal, fun T => ?_⟩
    rw [eLpNorm_one_tail (h.1 T), ← ENNReal.ofReal_toReal htop]
    refine ENNReal.ofReal_le_ofReal ((integral_mono (integrable_tail (h.1 T) _)
      (integrable_tail (h.1 T) K) fun ω => tail_anti _ _ _ (Real.le_coe_toNNReal K)
        (abs_nonneg _)).trans (hK T))
  · rintro ⟨hmeas, h⟩
    have hint : ∀ T, Integrable (W T) P := fun T => by
      have hu := (uniformIntegrable_iff le_rfl ENNReal.one_ne_top).2 ⟨hmeas, h⟩
      exact memLp_one_iff_integrable.1 (hu.memLp T)
    refine ⟨hint, fun ε hε => ?_⟩
    obtain ⟨C, hC⟩ := h (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
    refine ⟨C, fun T => ?_⟩
    have := hC T
    rw [eLpNorm_one_tail (hint T)] at this
    exact (ENNReal.ofReal_le_ofReal_iff hε.le).1 this

end Bias
