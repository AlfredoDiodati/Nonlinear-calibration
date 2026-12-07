import Mathlib.Analysis.Calculus.MeanValue
import Bias.StochasticOrder

/-!
Item B9 of docs/new_theory_for_validation.md (Proposition D.1): a consistent root betahat_T of
the estimating equation s_T(beta) = 0 satisfies betahat_T - beta_0 = O_p(T^(-1/2)).

How the note's objects appear here, for each sample length T and outcome omega:
- `s T omega` is the map beta -> s_T(beta) on R^p (sup norm); its derivative (`fderiv`) is
  H_T(beta), a continuous linear map.
- The estimate betahat_T satisfies s_T(betahat_T) = 0 and
  betahat_T -> beta_0 in probability.
- Assumption B is used at beta_0 only: `Ainv T omega` is a left inverse of H_T(beta_0) whose
  operator norm is O_p(1).
- Assumption C on the ball of radius rho around beta_0:
  ||H_T(beta) - H_T(beta_0)|| <= Mbar_T ||beta - beta_0|| with Mbar_T = O_p(1). For
  s_T = T^-1 sum_t q_t, Mbar_T = T^-1 sum_t M_t, and E|M_t| <= C gives Mbar_T = O_p(1)
  (`B9_lipschitz_constant_bounded`).
- Property (P2), s_T(beta_0) = O_p(T^(-1/2)), is the hypothesis of
  `B9_root_T_consistency_of_score` and `B9_root_T_consistency_of_C_of_score`. The sufficient
  condition sup_T E (sqrt(T) ||s_T(beta_0)||)^q <= C for some q > 0 gives it by Markov's
  inequality (D.2); `B9_root_T_consistency` and `B9_root_T_consistency_of_C` take that form.

The proof follows steps 1 to 4 of B9 in the note. The mean value inequality with Assumption C
bounds s_T(betahat) - s_T(beta_0) - H_T(beta_0) (betahat - beta_0) by
Mbar_T ||betahat - beta_0||^2, so only H_T(beta_0) is inverted and Assumption B is needed at
beta_0 alone. A mean value theorem applied row by row would instead give a matrix whose rows
are H_T at different points. `root_error_bound` is this step for one sample, with no
probability involved; `B9_root_T_consistency_of_score` adds the probability bounds.
-/

open MeasureTheory Filter Topology

namespace Bias

variable {p : ℕ}

/-- Deterministic core of B9. If f is differentiable on the ball of radius rho around beta_0,
its derivative is Lipschitz at beta_0 with constant M on that ball, Ainv is a left inverse of
f'(beta_0), and b is a root of f in the ball close enough to beta_0 that
||Ainv|| M ||b - beta_0|| <= 1/2, then ||b - beta_0|| <= 2 ||Ainv|| ||f(beta_0)||. -/
theorem root_error_bound (f : (Fin p → ℝ) → (Fin p → ℝ)) (β0 b : Fin p → ℝ) {ρ M : ℝ}
    (hM : 0 ≤ M) (Ainv : (Fin p → ℝ) →L[ℝ] (Fin p → ℝ))
    (hdiff : ∀ β ∈ Metric.ball β0 ρ, DifferentiableAt ℝ f β)
    (hlip : ∀ β ∈ Metric.ball β0 ρ, ‖fderiv ℝ f β - fderiv ℝ f β0‖ ≤ M * ‖β - β0‖)
    (hinv : ∀ v, Ainv (fderiv ℝ f β0 v) = v) (hb : b ∈ Metric.ball β0 ρ) (hroot : f b = 0)
    (hsmall : ‖Ainv‖ * M * ‖b - β0‖ ≤ 1 / 2) :
    ‖b - β0‖ ≤ 2 * ‖Ainv‖ * ‖f β0‖ := by
  set r := ‖b - β0‖ with hr_def
  have hr : r < ρ := by rwa [Metric.mem_ball, dist_eq_norm] at hb
  have hsub : Metric.closedBall β0 r ⊆ Metric.ball β0 ρ := Metric.closedBall_subset_ball hr
  -- Mean value inequality on the closed ball of radius r = ||b - beta_0||, where
  -- ||f'(x) - f'(beta_0)|| <= M r.
  have hmvt : ‖f b - f β0 - fderiv ℝ f β0 (b - β0)‖ ≤ M * r * ‖b - β0‖ :=
    (convex_closedBall β0 r).norm_image_sub_le_of_norm_fderiv_le'
      (fun x hx => hdiff x (hsub hx))
      (fun x hx => (hlip x (hsub hx)).trans (by
        gcongr
        rwa [Metric.mem_closedBall, dist_eq_norm] at hx))
      (Metric.mem_closedBall_self (norm_nonneg _))
      (by rw [Metric.mem_closedBall, dist_eq_norm])
  set e := f b - f β0 - fderiv ℝ f β0 (b - β0) with he
  -- Since f(b) = 0, f'(beta_0)(b - beta_0) = -f(beta_0) - e, and Ainv recovers b - beta_0.
  have hkey : b - β0 = Ainv (-(f β0) - e) := by
    rw [← hinv (b - β0)]
    congr 1
    rw [he, hroot]
    abel
  have hbound : r ≤ ‖Ainv‖ * (‖f β0‖ + M * r * r) := by
    calc r = ‖Ainv (-(f β0) - e)‖ := by rw [hr_def, ← hkey]
      _ ≤ ‖Ainv‖ * ‖-(f β0) - e‖ := Ainv.le_opNorm _
      _ ≤ ‖Ainv‖ * (‖f β0‖ + M * r * r) := by
          gcongr
          calc ‖-(f β0) - e‖ ≤ ‖-(f β0)‖ + ‖e‖ := norm_sub_le _ _
            _ = ‖f β0‖ + ‖e‖ := by rw [norm_neg]
            _ ≤ ‖f β0‖ + M * r * r := by rw [← hr_def] at hmvt; linarith
  have hhalf : ‖Ainv‖ * (M * r * r) ≤ r / 2 := by
    have := mul_le_mul_of_nonneg_right hsmall (norm_nonneg (b - β0))
    rw [← hr_def] at this
    nlinarith
  nlinarith [norm_nonneg Ainv, norm_nonneg (f β0)]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Assumption C's constant: Mbar_T >= 0 with sup_T E Mbar_T <= C is O_p(1) (Markov). -/
theorem B9_lipschitz_constant_bounded (M : ℕ → Ω → ℝ) (hM0 : ∀ T ω, 0 ≤ M T ω) {C : ℝ}
    (hint : ∀ T, Integrable (M T) P) (hC : ∀ T, ∫ ω, M T ω ∂P ≤ C) :
    BoundedInProbability P M :=
  boundedInProbability_of_moment M hM0 one_pos (fun T => by simpa using hint T)
    (fun T => by simpa using hC T)

/-- B9 under property (P2): sqrt(T) ||betahat_T - beta_0|| = O_p(1) when
sqrt(T) ||s_T(beta_0)|| = O_p(1). Hypotheses, in order: differentiability on the ball
(Assumption A), the Lipschitz bound with Mbar_T = O_p(1) (Assumption C), a left inverse of
H_T(beta_0) with O_p(1) norm (Assumption B at beta_0), betahat_T a root and consistent, and
s_T(beta_0) = O_p(T^(-1/2)). -/
theorem B9_root_T_consistency_of_score (s : ℕ → Ω → (Fin p → ℝ) → (Fin p → ℝ))
    (βhat : ℕ → Ω → Fin p → ℝ) (β0 : Fin p → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (Ainv : ℕ → Ω → ((Fin p → ℝ) →L[ℝ] (Fin p → ℝ))) (M : ℕ → Ω → ℝ)
    (hdiff : ∀ T ω, ∀ β ∈ Metric.ball β0 ρ, DifferentiableAt ℝ (s T ω) β)
    (hlip : ∀ T ω, ∀ β ∈ Metric.ball β0 ρ,
      ‖fderiv ℝ (s T ω) β - fderiv ℝ (s T ω) β0‖ ≤ M T ω * ‖β - β0‖)
    (hM0 : ∀ T ω, 0 ≤ M T ω) (hMbound : BoundedInProbability P M)
    (hinv : ∀ T ω v, Ainv T ω (fderiv ℝ (s T ω) β0 v) = v)
    (hAbound : BoundedInProbability P fun T ω => ‖Ainv T ω‖)
    (hroot : ∀ T ω, s T ω (βhat T ω) = 0)
    (hcons : TendstoInMeasure P βhat atTop fun _ => β0)
    (hscore : BoundedInProbability P fun (T : ℕ) ω => Real.sqrt T * ‖s T ω β0‖) :
    BoundedInProbability P fun (T : ℕ) ω => Real.sqrt T * ‖βhat T ω - β0‖ := by
  intro δ hδ
  -- Four events of probability at most delta/4 each, eventually: ||Ainv|| > K1, Mbar > K2,
  -- sqrt(T) ||s_T(beta_0)|| > K3, and ||betahat - beta_0|| >= eta. Off all of them the
  -- deterministic core applies.
  obtain ⟨K1, h1⟩ := hAbound (δ / 4) (by linarith)
  obtain ⟨K2, h2⟩ := hMbound (δ / 4) (by linarith)
  obtain ⟨K3, h3⟩ := hscore (δ / 4) (by linarith)
  set K1' := max K1 1 with hK1'
  set K2' := max K2 1 with hK2'
  set K3' := max K3 0 with hK3'
  have hK1pos : 0 < K1' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hK2pos : 0 < K2' := lt_of_lt_of_le one_pos (le_max_right _ _)
  -- eta keeps betahat inside the ball and makes ||Ainv|| Mbar ||betahat - beta_0|| <= 1/2.
  set η := min (ρ / 2) (1 / (2 * K1' * K2')) with hη
  have hηpos : 0 < η := lt_min (by linarith) (by positivity)
  have h4 := ((tendstoInMeasure_iff_measureReal_norm.1 hcons) η hηpos).eventually
    (gt_mem_nhds (show (0 : ℝ) < δ / 4 by linarith))
  -- Off the four events, the deterministic bound gives
  -- sqrt(T) ||betahat - beta_0|| <= 2 ||Ainv|| sqrt(T) ||s_T(beta_0)|| <= 2 K1' K3'.
  refine ⟨2 * K1' * K3', ?_⟩
  filter_upwards [h1, h2, h3, h4] with T hT1 hT2 hT3 hT4
  have hsub : {ω | 2 * K1' * K3' < Real.sqrt T * ‖βhat T ω - β0‖}
      ⊆ (({ω | K1 < ‖Ainv T ω‖} ∪ {ω | K2 < M T ω})
        ∪ {ω | K3 < Real.sqrt T * ‖s T ω β0‖}) ∪ {ω | η ≤ ‖βhat T ω - β0‖} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra hc
    push Not at hc
    obtain ⟨⟨⟨hA, hMω⟩, hs⟩, hclose⟩ := hc
    have hA' : ‖Ainv T ω‖ ≤ K1' := hA.trans (le_max_left _ _)
    have hM' : M T ω ≤ K2' := hMω.trans (le_max_left _ _)
    have hs' : Real.sqrt T * ‖s T ω β0‖ ≤ K3' := hs.trans (le_max_left _ _)
    have hball : βhat T ω ∈ Metric.ball β0 ρ := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact lt_of_lt_of_le hclose ((min_le_left _ _).trans (by linarith))
    have hsmall : ‖Ainv T ω‖ * M T ω * ‖βhat T ω - β0‖ ≤ 1 / 2 := by
      have hη' : ‖βhat T ω - β0‖ ≤ 1 / (2 * K1' * K2') := hclose.le.trans (min_le_right _ _)
      calc ‖Ainv T ω‖ * M T ω * ‖βhat T ω - β0‖ ≤ K1' * K2' * (1 / (2 * K1' * K2')) := by
            gcongr
            · exact hM0 T ω
        _ = 1 / 2 := by field_simp
    have hcore := root_error_bound (s T ω) β0 (βhat T ω) (hM0 T ω) (Ainv T ω) (hdiff T ω)
      (hlip T ω) (hinv T ω) hball (hroot T ω) hsmall
    have : Real.sqrt T * ‖βhat T ω - β0‖ ≤ 2 * K1' * K3' := by
      calc Real.sqrt T * ‖βhat T ω - β0‖ ≤ Real.sqrt T * (2 * ‖Ainv T ω‖ * ‖s T ω β0‖) :=
            mul_le_mul_of_nonneg_left hcore (Real.sqrt_nonneg _)
        _ = 2 * ‖Ainv T ω‖ * (Real.sqrt T * ‖s T ω β0‖) := by ring
        _ ≤ 2 * K1' * K3' := by
            gcongr
    linarith
  have h4' : P.real {ω | η ≤ ‖βhat T ω - β0‖} ≤ δ / 4 := by
    simpa using hT4.le
  calc P.real {ω | 2 * K1' * K3' < Real.sqrt T * ‖βhat T ω - β0‖}
      ≤ P.real ((({ω | K1 < ‖Ainv T ω‖} ∪ {ω | K2 < M T ω})
        ∪ {ω | K3 < Real.sqrt T * ‖s T ω β0‖}) ∪ {ω | η ≤ ‖βhat T ω - β0‖}) :=
        measureReal_mono hsub
    _ ≤ P.real {ω | K1 < ‖Ainv T ω‖} + P.real {ω | K2 < M T ω}
        + P.real {ω | K3 < Real.sqrt T * ‖s T ω β0‖} + P.real {ω | η ≤ ‖βhat T ω - β0‖} := by
        refine (measureReal_union_le _ _).trans ?_
        gcongr
        refine (measureReal_union_le _ _).trans ?_
        gcongr
        exact measureReal_union_le _ _
    _ ≤ δ := by linarith

/-- B9 under the sufficient condition: sqrt(T) ||betahat_T - beta_0|| = O_p(1) when
sup_T E(sqrt(T) ||s_T(beta_0)||)^q is finite for some q > 0, which gives (P2) by Markov's
inequality (D.2). The other hypotheses are those of `B9_root_T_consistency_of_score`. -/
theorem B9_root_T_consistency (s : ℕ → Ω → (Fin p → ℝ) → (Fin p → ℝ))
    (βhat : ℕ → Ω → Fin p → ℝ) (β0 : Fin p → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (Ainv : ℕ → Ω → ((Fin p → ℝ) →L[ℝ] (Fin p → ℝ))) (M : ℕ → Ω → ℝ)
    (hdiff : ∀ T ω, ∀ β ∈ Metric.ball β0 ρ, DifferentiableAt ℝ (s T ω) β)
    (hlip : ∀ T ω, ∀ β ∈ Metric.ball β0 ρ,
      ‖fderiv ℝ (s T ω) β - fderiv ℝ (s T ω) β0‖ ≤ M T ω * ‖β - β0‖)
    (hM0 : ∀ T ω, 0 ≤ M T ω) (hMbound : BoundedInProbability P M)
    (hinv : ∀ T ω v, Ainv T ω (fderiv ℝ (s T ω) β0 v) = v)
    (hAbound : BoundedInProbability P fun T ω => ‖Ainv T ω‖)
    (hroot : ∀ T ω, s T ω (βhat T ω) = 0)
    (hcons : TendstoInMeasure P βhat atTop fun _ => β0)
    {q C : ℝ} (hq : 0 < q)
    (hsint : ∀ T : ℕ, Integrable (fun ω => (Real.sqrt T * ‖s T ω β0‖) ^ q) P)
    (hsC : ∀ T : ℕ, ∫ ω, (Real.sqrt T * ‖s T ω β0‖) ^ q ∂P ≤ C) :
    BoundedInProbability P fun (T : ℕ) ω => Real.sqrt T * ‖βhat T ω - β0‖ :=
  B9_root_T_consistency_of_score s βhat β0 hρ Ainv M hdiff hlip hM0 hMbound hinv hAbound hroot
    hcons (boundedInProbability_of_moment _
      (fun T ω => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hq hsint hsC)

/-- The Lipschitz bound on H_T that `B9_root_T_consistency` takes as a hypothesis, derived from
Assumptions A and C for one sample. If H has derivative R(beta) on the ball of radius rho
around beta_0 (R_T = T^-1 sum_t nabla^2 q_t is the derivative of H_T) and
||R(beta) - R(beta_0)|| <= Mc ||beta - beta_0|| there (Assumption C averaged over t), then
||R(beta)|| <= ||R(beta_0)|| + rho Mc on the ball, and the mean value inequality gives
||H(beta) - H(beta_0)|| <= (||R(beta_0)|| + rho Mc) ||beta - beta_0||. The constant is M'_T of
B9 in the note (item F7). -/
theorem lipschitz_of_assumption_C {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Hf : E → (E →L[ℝ] E)) (Rf : E → (E →L[ℝ] E →L[ℝ] E)) (β0 : E) {ρ Mc : ℝ} (hρ : 0 < ρ)
    (hMc : 0 ≤ Mc) (hderiv : ∀ β ∈ Metric.ball β0 ρ, HasFDerivAt Hf (Rf β) β)
    (hlip : ∀ β ∈ Metric.ball β0 ρ, ‖Rf β - Rf β0‖ ≤ Mc * ‖β - β0‖) :
    ∀ β ∈ Metric.ball β0 ρ, ‖Hf β - Hf β0‖ ≤ (‖Rf β0‖ + ρ * Mc) * ‖β - β0‖ := by
  intro β hβ
  have hbound : ∀ x ∈ Metric.ball β0 ρ, ‖Rf x‖ ≤ ‖Rf β0‖ + ρ * Mc := by
    intro x hx
    have hx' : ‖x - β0‖ < ρ := by rwa [Metric.mem_ball, dist_eq_norm] at hx
    calc ‖Rf x‖ = ‖Rf β0 + (Rf x - Rf β0)‖ := by congr 1; abel
      _ ≤ ‖Rf β0‖ + ‖Rf x - Rf β0‖ := norm_add_le (Rf β0) (Rf x - Rf β0)
      _ ≤ ‖Rf β0‖ + Mc * ‖x - β0‖ := by gcongr; exact hlip x hx
      _ ≤ ‖Rf β0‖ + ρ * Mc := by nlinarith [norm_nonneg (x - β0)]
  exact (convex_ball β0 ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun x hx => (hderiv x hx).hasFDerivWithinAt) hbound (Metric.mem_ball_self hρ) hβ

/-- B9 with Assumption C in its own form, under property (P2): the Lipschitz hypothesis of
`B9_root_T_consistency_of_score` on H_T is replaced by H_T having derivative R_T on the ball,
R_T Lipschitz with constant Mbar_T = O_p(1) (Assumption C), and ||R_T(beta_0)|| = O_p(1) (from
Assumption A, which gives E ||nabla^2 q_t(beta_0)|| finite). The Lipschitz constant of H_T is
then ||R_T(beta_0)|| + rho Mbar_T, by `lipschitz_of_assumption_C`. -/
theorem B9_root_T_consistency_of_C_of_score (s : ℕ → Ω → (Fin p → ℝ) → (Fin p → ℝ))
    (βhat : ℕ → Ω → Fin p → ℝ) (β0 : Fin p → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (Hfun : ℕ → Ω → (Fin p → ℝ) → ((Fin p → ℝ) →L[ℝ] (Fin p → ℝ)))
    (Rfun : ℕ → Ω → (Fin p → ℝ) → ((Fin p → ℝ) →L[ℝ] (Fin p → ℝ) →L[ℝ] (Fin p → ℝ)))
    (Mbar : ℕ → Ω → ℝ)
    (hs : ∀ T ω, ∀ β ∈ Metric.ball β0 ρ, HasFDerivAt (s T ω) (Hfun T ω β) β)
    (hH : ∀ T ω, ∀ β ∈ Metric.ball β0 ρ, HasFDerivAt (Hfun T ω) (Rfun T ω β) β)
    (hlipR : ∀ T ω, ∀ β ∈ Metric.ball β0 ρ,
      ‖Rfun T ω β - Rfun T ω β0‖ ≤ Mbar T ω * ‖β - β0‖)
    (hM0 : ∀ T ω, 0 ≤ Mbar T ω) (hMbound : BoundedInProbability P Mbar)
    (hR0bound : BoundedInProbability P fun T ω => ‖Rfun T ω β0‖)
    (Ainv : ℕ → Ω → ((Fin p → ℝ) →L[ℝ] (Fin p → ℝ)))
    (hinv : ∀ T ω v, Ainv T ω (Hfun T ω β0 v) = v)
    (hAbound : BoundedInProbability P fun T ω => ‖Ainv T ω‖)
    (hroot : ∀ T ω, s T ω (βhat T ω) = 0)
    (hcons : TendstoInMeasure P βhat atTop fun _ => β0)
    (hscore : BoundedInProbability P fun (T : ℕ) ω => Real.sqrt T * ‖s T ω β0‖) :
    BoundedInProbability P fun (T : ℕ) ω => Real.sqrt T * ‖βhat T ω - β0‖ := by
  have hβ0 : β0 ∈ Metric.ball β0 ρ := Metric.mem_ball_self hρ
  have hfd : ∀ T ω, ∀ β ∈ Metric.ball β0 ρ, fderiv ℝ (s T ω) β = Hfun T ω β :=
    fun T ω β hβ => (hs T ω β hβ).fderiv
  have hconst : BoundedInProbability P fun T ω => ‖Rfun T ω β0‖ + ρ * Mbar T ω :=
    boundedInProbability_add hR0bound
      (boundedInProbability_mul hM0 (boundedInProbability_const_le ρ fun _ _ => le_rfl) hMbound)
  refine B9_root_T_consistency_of_score s βhat β0 hρ Ainv
    (fun T ω => ‖Rfun T ω β0‖ + ρ * Mbar T ω)
    (fun T ω β hβ => (hs T ω β hβ).differentiableAt) ?_
    (fun T ω => add_nonneg (norm_nonneg (Rfun T ω β0)) (mul_nonneg hρ.le (hM0 T ω))) hconst ?_
    hAbound hroot hcons hscore
  · intro T ω β hβ
    rw [hfd T ω β hβ, hfd T ω β0 hβ0]
    exact lipschitz_of_assumption_C (Hfun T ω) (Rfun T ω) β0 hρ (hM0 T ω) (hH T ω) (hlipR T ω) β hβ
  · intro T ω v
    rw [hfd T ω β0 hβ0]
    exact hinv T ω v

/-- B9 with Assumption C in its own form, under the sufficient condition: a bounded moment of
sqrt(T) ||s_T(beta_0)|| of some order q > 0 in place of (P2).
It is `B9_root_T_consistency_of_C_of_score` with (P2) from Markov's inequality (D.2). -/
theorem B9_root_T_consistency_of_C (s : ℕ → Ω → (Fin p → ℝ) → (Fin p → ℝ))
    (βhat : ℕ → Ω → Fin p → ℝ) (β0 : Fin p → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (Hfun : ℕ → Ω → (Fin p → ℝ) → ((Fin p → ℝ) →L[ℝ] (Fin p → ℝ)))
    (Rfun : ℕ → Ω → (Fin p → ℝ) → ((Fin p → ℝ) →L[ℝ] (Fin p → ℝ) →L[ℝ] (Fin p → ℝ)))
    (Mbar : ℕ → Ω → ℝ)
    (hs : ∀ T ω, ∀ β ∈ Metric.ball β0 ρ, HasFDerivAt (s T ω) (Hfun T ω β) β)
    (hH : ∀ T ω, ∀ β ∈ Metric.ball β0 ρ, HasFDerivAt (Hfun T ω) (Rfun T ω β) β)
    (hlipR : ∀ T ω, ∀ β ∈ Metric.ball β0 ρ,
      ‖Rfun T ω β - Rfun T ω β0‖ ≤ Mbar T ω * ‖β - β0‖)
    (hM0 : ∀ T ω, 0 ≤ Mbar T ω) (hMbound : BoundedInProbability P Mbar)
    (hR0bound : BoundedInProbability P fun T ω => ‖Rfun T ω β0‖)
    (Ainv : ℕ → Ω → ((Fin p → ℝ) →L[ℝ] (Fin p → ℝ)))
    (hinv : ∀ T ω v, Ainv T ω (Hfun T ω β0 v) = v)
    (hAbound : BoundedInProbability P fun T ω => ‖Ainv T ω‖)
    (hroot : ∀ T ω, s T ω (βhat T ω) = 0)
    (hcons : TendstoInMeasure P βhat atTop fun _ => β0)
    {q C : ℝ} (hq : 0 < q)
    (hsint : ∀ T : ℕ, Integrable (fun ω => (Real.sqrt T * ‖s T ω β0‖) ^ q) P)
    (hsC : ∀ T : ℕ, ∫ ω, (Real.sqrt T * ‖s T ω β0‖) ^ q ∂P ≤ C) :
    BoundedInProbability P fun (T : ℕ) ω => Real.sqrt T * ‖βhat T ω - β0‖ :=
  B9_root_T_consistency_of_C_of_score s βhat β0 hρ Hfun Rfun Mbar hs hH hlipR hM0 hMbound
    hR0bound Ainv hinv hAbound hroot hcons (boundedInProbability_of_moment _
      (fun T ω => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hq hsint hsC)

/-- The hypothesis ||R_T(beta_0)|| = O_p(1) of `B9_root_T_consistency_of_C`, from Assumption A.
With R_T(beta_0) = T^-1 sum_{t<T} X_t and X_t = nabla^2 q_t(beta_0), the triangle inequality
gives E ||R_T(beta_0)|| <= T^-1 sum_t E ||X_t|| <= C when E ||X_t|| <= C for every t, and
Markov's inequality (`B9_lipschitz_constant_bounded`) turns the bounded mean into O_p(1). -/
theorem average_norm_boundedInProbability {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (X : ℕ → Ω → F) (hmeas : ∀ t, AEStronglyMeasurable (X t) P)
    (hint : ∀ t, Integrable (fun ω => ‖X t ω‖) P) {C : ℝ} (hC : ∀ t, ∫ ω, ‖X t ω‖ ∂P ≤ C) :
    BoundedInProbability P fun (T : ℕ) ω => ‖(T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, X t ω‖ := by
  have hC0 : 0 ≤ C := le_trans (integral_nonneg fun ω => norm_nonneg _) (hC 0)
  have hdom : ∀ (T : ℕ) ω, ‖(T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, X t ω‖
      ≤ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ‖X t ω‖ := fun T ω => by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T))]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr (Nat.cast_nonneg T))
  have hgi : ∀ T : ℕ, Integrable (fun ω => (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ‖X t ω‖) P :=
    fun T => (integrable_finsetSum _ fun t _ => hint t).const_mul _
  refine B9_lipschitz_constant_bounded _ (fun T ω => norm_nonneg _) (C := C)
    (fun T => ?_) (fun T => ?_)
  · refine (hgi T).mono' ?_ (Filter.Eventually.of_forall fun ω => ?_)
    · exact ((Finset.aestronglyMeasurable_sum (Finset.range T)
        fun t _ => hmeas t).const_smul ((T : ℝ)⁻¹)).norm.congr
        (Filter.Eventually.of_forall fun ω => by simp [Finset.sum_apply])
    · rw [Real.norm_of_nonneg (norm_nonneg _)]
      exact hdom T ω
  · calc ∫ ω, ‖(T : ℝ)⁻¹ • ∑ t ∈ Finset.range T, X t ω‖ ∂P
        ≤ ∫ ω, (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ‖X t ω‖ ∂P :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω => norm_nonneg _) (hgi T)
            (Filter.Eventually.of_forall (hdom T))
      _ = (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∫ ω, ‖X t ω‖ ∂P := by
          rw [integral_const_mul, integral_finsetSum _ fun t _ => hint t]
      _ ≤ C := by
          rcases Nat.eq_zero_or_pos T with h | h
          · subst h
            simpa using hC0
          · have hsum : ∑ t ∈ Finset.range T, ∫ ω, ‖X t ω‖ ∂P ≤ T * C := by
              calc ∑ t ∈ Finset.range T, ∫ ω, ‖X t ω‖ ∂P ≤ ∑ t ∈ Finset.range T, C :=
                    Finset.sum_le_sum fun t _ => hC t
                _ = T * C := by simp
            rw [inv_mul_le_iff₀ (by exact_mod_cast h)]
            exact hsum

end Bias
