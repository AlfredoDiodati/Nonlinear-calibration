import Mathlib.Analysis.Calculus.MeanValue
import Bias.StochasticOrder

/-!
Stochastic parts of B1' and B3' in docs/precise_statements_B1_B3_B8.md: the remainders of the
second-order expansions of g(betahat) and of (H_T(betahat) - H)(betahat - beta_0) are
O_p(T^(-3/2)), stated as T^(3/2) |remainder| = O_p(1); with R_T(beta_0) -> R only in
probability the second remainder is o_p(T^-1) (`B3_expansion_remainder_of_tendsto`). Also the
exact OLS remainder (B1.4) and the moment bound it gives for a linear g.

How the objects appear here, for each sample length T and outcome omega, on R^p with the sup
norm:
- The random vectors named delta 1 and delta 2 are delta_1, delta_2 of (1.2)-(1.3); the
  expansion (1.1) is written as betahat - beta_0 = delta_1 + e with e = delta_2 + rho^beta, so
  `e` is O_p(T^-1).
- B1'(a) takes the orders of delta_1, delta_2 and rho^beta from (1.1). B3'(a) takes, as
  Proposition A.1(a) of the full document lists them, root-T consistency,
  sqrt(T) ||delta_1 + e|| = O_p(1), and T ||e|| = O_p(1); the order of delta_1 follows
  (`bounded_scaled_delta1`).
- Linear and bilinear maps are continuous linear maps, so operator norms bound them:
  `a` is grad g(beta_0)', `B` the Hessian of g as a bilinear form, `Hfun` gives H_T(beta),
  `Rfun` its derivative R_T(beta) as a bilinear map, `H` and `R` the expectations at beta_0.
- The Taylor bound for g is taken as a hypothesis on the ball ||h|| < r0; a three times
  continuously differentiable g satisfies it by Taylor's theorem.
- Scalings are written with s = sqrt(T): T^(1/2) = s, T = s^2, T^(3/2) = s^3. Every bound is a
  polynomial in the O_p(1) quantities s ||delta_1||, s^2 ||e||, s ||H_T(beta_0) - H|| and so
  on, which is O_p(1) by `boundedInProbability_add` and `boundedInProbability_mul`.
- The Taylor bound for g and the Lipschitz bound for R_T hold on a ball around beta_0; the
  events where betahat is outside the ball have probability tending to zero, because
  sqrt(T) ||betahat - beta_0|| = O_p(1).
-/

open MeasureTheory Filter Topology

namespace Bias

variable {p : ℕ}

local notation "E" => Fin p → ℝ

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- With s = sqrt(T) in {0} or [1, infinity): s ||delta_1 + e|| <= s ||delta_1|| + s^2 ||e||. -/
theorem scaled_sum_le (s : ℝ) (hs : s = 0 ∨ 1 ≤ s) (x y : E) :
    s * ‖x + y‖ ≤ s * ‖x‖ + s ^ 2 * ‖y‖ := by
  rcases hs with h | h
  · simp [h]
  · have hy : s * ‖y‖ ≤ s ^ 2 * ‖y‖ := by
      have : s ≤ s ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
    calc s * ‖x + y‖ ≤ s * (‖x‖ + ‖y‖) := by gcongr; exact norm_add_le _ _
      _ ≤ s * ‖x‖ + s ^ 2 * ‖y‖ := by nlinarith

/-- sqrt(T) ||betahat - beta_0|| = O_p(1) from the expansion betahat - beta_0 = delta_1 + e. -/
theorem bounded_scaled_increment (δ1 e : ℕ → Ω → E)
    (h1 : BoundedInProbability P fun T ω => Real.sqrt T * ‖δ1 T ω‖)
    (he : BoundedInProbability P fun T ω => (T : ℝ) * ‖e T ω‖) :
    BoundedInProbability P fun T ω => Real.sqrt T * ‖δ1 T ω + e T ω‖ := by
  refine boundedInProbability_mono (fun T ω => ?_) (boundedInProbability_add h1 he)
  have := scaled_sum_le (Real.sqrt T) (sqrt_nat_cases T) (δ1 T ω) (e T ω)
  rwa [Real.sq_sqrt (Nat.cast_nonneg T)] at this

/-- P(||delta_1 + e|| >= r) -> 0, so the bounds that hold on a ball eventually apply. -/
theorem prob_outside_ball (δ1 e : ℕ → Ω → E)
    (h1 : BoundedInProbability P fun T ω => Real.sqrt T * ‖δ1 T ω‖)
    (he : BoundedInProbability P fun T ω => (T : ℝ) * ‖e T ω‖) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun T => P.real {ω | r ≤ ‖δ1 T ω + e T ω‖}) atTop (𝓝 0) :=
  tendsto_prob_ge_of_scaled_bounded (fun T => Real.sqrt T) tendsto_sqrt_nat
    (bounded_scaled_increment δ1 e h1 he) hr

/-- sqrt(T) ||delta_1|| = O_p(1) from root-T consistency, sqrt(T) ||delta_1 + e|| = O_p(1), and
T ||e|| = O_p(1), since sqrt(T) ||delta_1|| <= sqrt(T) ||delta_1 + e|| + T ||e||. -/
theorem bounded_scaled_delta1 (δ1 e : ℕ → Ω → E)
    (hcons : BoundedInProbability P fun T ω => Real.sqrt T * ‖δ1 T ω + e T ω‖)
    (he : BoundedInProbability P fun T ω => (T : ℝ) * ‖e T ω‖) :
    BoundedInProbability P fun T ω => Real.sqrt T * ‖δ1 T ω‖ := by
  refine boundedInProbability_mono (fun T ω => ?_) (boundedInProbability_add hcons he)
  have hx : ‖δ1 T ω‖ ≤ ‖δ1 T ω + e T ω‖ + ‖e T ω‖ := by
    calc ‖δ1 T ω‖ = ‖(δ1 T ω + e T ω) - e T ω‖ := by rw [add_sub_cancel_right]
      _ ≤ _ := norm_sub_le _ _
  have hs : Real.sqrt T * ‖e T ω‖ ≤ (T : ℝ) * ‖e T ω‖ := by
    rcases sqrt_nat_cases T with h0 | h1
    · rw [h0, zero_mul]; positivity
    · have : Real.sqrt T ≤ T := by
        nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) T)]
      exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
  calc Real.sqrt T * ‖δ1 T ω‖ ≤ Real.sqrt T * (‖δ1 T ω + e T ω‖ + ‖e T ω‖) :=
        mul_le_mul_of_nonneg_left hx (Real.sqrt_nonneg _)
    _ ≤ _ := by rw [mul_add]; linarith

/-- Deterministic bound behind B1'(a). With h = delta_1 + e, e = delta_2 + rho, s = sqrt(T)
in {0} or [1, infinity), and the Taylor bound at h, the expansion remainder of g satisfies
s^3 |remainder| <= L (u + w)^3 + ||a|| v + (1/2) ||B|| (2 u w + w^2), where
u = s ||delta_1||, v = s^3 ||rho|| and w = s^2 ||delta_2|| + s^3 ||rho||. -/
theorem B1_remainder_bound (g : E → ℝ) (β0 : E) (a : E →L[ℝ] ℝ) (B : E →L[ℝ] E →L[ℝ] ℝ)
    {L : ℝ} (hL : 0 ≤ L) (s : ℝ) (hs : s = 0 ∨ 1 ≤ s) (δ1 δ2 ρ : E)
    (htaylor : |g (β0 + (δ1 + δ2 + ρ)) - g β0 - a (δ1 + δ2 + ρ)
      - (1 / 2) * B (δ1 + δ2 + ρ) (δ1 + δ2 + ρ)| ≤ L * ‖δ1 + δ2 + ρ‖ ^ 3) :
    s ^ 3 * |g (β0 + (δ1 + δ2 + ρ)) - g β0 - a (δ1 + δ2) - (1 / 2) * B δ1 δ1|
      ≤ L * (s * ‖δ1‖ + (s ^ 2 * ‖δ2‖ + s ^ 3 * ‖ρ‖)) ^ 3 + ‖a‖ * (s ^ 3 * ‖ρ‖)
        + (1 / 2) * ‖B‖ * (2 * (s * ‖δ1‖) * (s ^ 2 * ‖δ2‖ + s ^ 3 * ‖ρ‖)
          + (s ^ 2 * ‖δ2‖ + s ^ 3 * ‖ρ‖) ^ 2) := by
  rcases hs with h0 | hs1
  · subst h0; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
      mul_zero, add_zero, zero_add]; positivity
  set e := δ2 + ρ with he_def
  set h := δ1 + δ2 + ρ with hh_def
  have hh : h = δ1 + e := by rw [hh_def, he_def, add_assoc]
  set u := s * ‖δ1‖
  set w := s ^ 2 * ‖δ2‖ + s ^ 3 * ‖ρ‖
  have hs0 : 0 ≤ s := by linarith
  -- s^2 ||e|| <= w and s ||e|| <= w, since 1 <= s <= s^2 <= s^3.
  have hs2 : s ^ 2 ≤ s ^ 3 := by nlinarith
  have hs12 : s ≤ s ^ 2 := by nlinarith
  have he2 : s ^ 2 * ‖e‖ ≤ w := by
    calc s ^ 2 * ‖e‖ ≤ s ^ 2 * (‖δ2‖ + ‖ρ‖) := by gcongr; exact norm_add_le _ _
      _ ≤ s ^ 2 * ‖δ2‖ + s ^ 3 * ‖ρ‖ := by nlinarith [norm_nonneg ρ]
  have he1 : s * ‖e‖ ≤ w := le_trans (mul_le_mul_of_nonneg_right hs12 (norm_nonneg _)) he2
  have hhs : s * ‖h‖ ≤ u + w := by
    calc s * ‖h‖ ≤ s * (‖δ1‖ + ‖e‖) := by rw [hh]; gcongr; exact norm_add_le _ _
      _ ≤ u + w := by nlinarith
  have hw0 : 0 ≤ w := by positivity
  have hu0 : 0 ≤ u := by positivity
  -- remainder = Taylor remainder + a rho + (1/2)(B h h - B delta_1 delta_1), and
  -- B h h - B delta_1 delta_1 = B delta_1 e + B e delta_1 + B e e.
  have hsplit : g (β0 + h) - g β0 - a (δ1 + δ2) - (1 / 2) * B δ1 δ1
      = (g (β0 + h) - g β0 - a h - (1 / 2) * B h h) + a ρ
        + (1 / 2) * (B δ1 e + B e δ1 + B e e) := by
    rw [hh]
    simp only [map_add, ContinuousLinearMap.add_apply, he_def]
    ring
  have hB : |B δ1 e + B e δ1 + B e e| ≤ ‖B‖ * (2 * ‖δ1‖ * ‖e‖ + ‖e‖ ^ 2) := by
    have h1 := B.le_opNorm₂ δ1 e
    have h2 := B.le_opNorm₂ e δ1
    have h3 := B.le_opNorm₂ e e
    rw [Real.norm_eq_abs] at h1 h2 h3
    calc |B δ1 e + B e δ1 + B e e| ≤ |B δ1 e| + |B e δ1| + |B e e| := abs_add_three _ _ _
      _ ≤ ‖B‖ * ‖δ1‖ * ‖e‖ + ‖B‖ * ‖e‖ * ‖δ1‖ + ‖B‖ * ‖e‖ * ‖e‖ := by linarith
      _ = ‖B‖ * (2 * ‖δ1‖ * ‖e‖ + ‖e‖ ^ 2) := by ring
  have ha : |a ρ| ≤ ‖a‖ * ‖ρ‖ := by rw [← Real.norm_eq_abs]; exact a.le_opNorm ρ
  have hcube : s ^ 3 * (L * ‖h‖ ^ 3) ≤ L * (u + w) ^ 3 := by
    have : s ^ 3 * ‖h‖ ^ 3 = (s * ‖h‖) ^ 3 := by ring
    rw [mul_left_comm, this]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hhs 3) hL
  have hquad : s ^ 3 * (2 * ‖δ1‖ * ‖e‖ + ‖e‖ ^ 2) ≤ 2 * u * w + w ^ 2 := by
    have : s ^ 3 * (2 * ‖δ1‖ * ‖e‖ + ‖e‖ ^ 2) = 2 * u * (s ^ 2 * ‖e‖) + (s ^ 2 * ‖e‖) * (s * ‖e‖) := by
      ring
    rw [this]
    nlinarith [norm_nonneg e, mul_nonneg hs0 (norm_nonneg e)]
  rw [hsplit]
  calc s ^ 3 * |(g (β0 + h) - g β0 - a h - (1 / 2) * B h h) + a ρ
        + (1 / 2) * (B δ1 e + B e δ1 + B e e)|
      ≤ s ^ 3 * (L * ‖h‖ ^ 3 + ‖a‖ * ‖ρ‖ + (1 / 2) * (‖B‖ * (2 * ‖δ1‖ * ‖e‖ + ‖e‖ ^ 2))) := by
        gcongr
        calc _ ≤ |g (β0 + h) - g β0 - a h - (1 / 2) * B h h| + |a ρ|
              + |(1 / 2) * (B δ1 e + B e δ1 + B e e)| := abs_add_three _ _ _
          _ ≤ _ := by
              rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
              gcongr
    _ = s ^ 3 * (L * ‖h‖ ^ 3) + ‖a‖ * (s ^ 3 * ‖ρ‖)
        + (1 / 2) * ‖B‖ * (s ^ 3 * (2 * ‖δ1‖ * ‖e‖ + ‖e‖ ^ 2)) := by ring
    _ ≤ _ := by gcongr

/-- B1'(a): if sqrt(T) ||delta_1||, T ||delta_2|| and T^(3/2) ||rho^beta|| are O_p(1), and g has
the second-order Taylor bound |g(beta_0 + h) - g(beta_0) - a h - (1/2) B h h| <= L ||h||^3 on
the ball ||h|| < r0 (which a three times continuously differentiable g satisfies), then the
remainder rho_T of (B1.1) satisfies T^(3/2) |rho_T| = O_p(1). Here betahat = beta_0 + delta_1 +
delta_2 + rho^beta, which defines rho^beta. -/
theorem B1_expansion_remainder (g : E → ℝ) (β0 : E) (a : E →L[ℝ] ℝ) (B : E →L[ℝ] E →L[ℝ] ℝ)
    {r0 L : ℝ} (hr0 : 0 < r0) (hL : 0 ≤ L)
    (htaylor : ∀ h : E, ‖h‖ < r0 →
      |g (β0 + h) - g β0 - a h - (1 / 2) * B h h| ≤ L * ‖h‖ ^ 3)
    (δ1 δ2 ρ : ℕ → Ω → E)
    (h1 : BoundedInProbability P fun T ω => Real.sqrt T * ‖δ1 T ω‖)
    (h2 : BoundedInProbability P fun T ω => (T : ℝ) * ‖δ2 T ω‖)
    (h3 : BoundedInProbability P fun T ω => (T : ℝ) * Real.sqrt T * ‖ρ T ω‖) :
    BoundedInProbability P fun T ω => (T : ℝ) * Real.sqrt T *
      |g (β0 + (δ1 T ω + δ2 T ω + ρ T ω)) - g β0 - a (δ1 T ω + δ2 T ω)
        - (1 / 2) * B (δ1 T ω) (δ1 T ω)| := by
  have hT : ∀ T : ℕ, (T : ℝ) = Real.sqrt T ^ 2 := fun T => (Real.sq_sqrt (Nat.cast_nonneg T)).symm
  have hT3 : ∀ T : ℕ, (T : ℝ) * Real.sqrt T = Real.sqrt T ^ 3 := fun T => by
    linear_combination (-Real.sqrt T) * (Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) T))
  -- e = delta_2 + rho is O_p(T^-1), since T ||rho|| <= T^(3/2) ||rho|| for T >= 1.
  set e : ℕ → Ω → E := fun T ω => δ2 T ω + ρ T ω with he_def
  have hw : BoundedInProbability P fun T ω =>
      Real.sqrt T ^ 2 * ‖δ2 T ω‖ + Real.sqrt T ^ 3 * ‖ρ T ω‖ := by
    have := boundedInProbability_add h2 h3
    refine boundedInProbability_mono (fun T ω => ?_) this
    rw [← hT T, ← hT3 T]
  have he : BoundedInProbability P fun T ω => (T : ℝ) * ‖e T ω‖ := by
    refine boundedInProbability_mono (fun T ω => ?_) hw
    show (T : ℝ) * ‖δ2 T ω + ρ T ω‖ ≤ _
    have hs : Real.sqrt T ^ 2 = (T : ℝ) := Real.sq_sqrt (Nat.cast_nonneg T)
    rcases sqrt_nat_cases T with h0 | h1'
    · have : (T : ℝ) = 0 := by rw [← hs, h0]; ring
      rw [this, zero_mul]; positivity
    · calc (T : ℝ) * ‖δ2 T ω + ρ T ω‖ = Real.sqrt T ^ 2 * ‖δ2 T ω + ρ T ω‖ := by rw [hs]
        _ ≤ Real.sqrt T ^ 2 * (‖δ2 T ω‖ + ‖ρ T ω‖) := by gcongr; exact norm_add_le _ _
        _ ≤ _ := by
            have : Real.sqrt T ^ 2 * ‖ρ T ω‖ ≤ Real.sqrt T ^ 3 * ‖ρ T ω‖ :=
              mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1' (by norm_num)) (norm_nonneg _)
            linarith
  have hu : BoundedInProbability P fun T ω => Real.sqrt T * ‖δ1 T ω‖ := h1
  have hv : BoundedInProbability P fun T ω => Real.sqrt T ^ 3 * ‖ρ T ω‖ :=
    boundedInProbability_mono (fun T ω => by rw [← hT3 T]) h3
  set u : ℕ → Ω → ℝ := fun T ω => Real.sqrt T * ‖δ1 T ω‖
  set w : ℕ → Ω → ℝ := fun T ω => Real.sqrt T ^ 2 * ‖δ2 T ω‖ + Real.sqrt T ^ 3 * ‖ρ T ω‖
  have hu0 : ∀ T ω, 0 ≤ u T ω := fun T ω => by positivity
  have hw0 : ∀ T ω, 0 ≤ w T ω := fun T ω => by positivity
  -- The dominating polynomial is O_p(1).
  have hY : BoundedInProbability P fun T ω => L * (u T ω + w T ω) ^ 3
      + ‖a‖ * (Real.sqrt T ^ 3 * ‖ρ T ω‖)
      + (1 / 2) * ‖B‖ * (2 * u T ω * w T ω + w T ω ^ 2) := by
    have huw := boundedInProbability_add hu hw
    have huw0 : ∀ T ω, 0 ≤ u T ω + w T ω := fun T ω => add_nonneg (hu0 T ω) (hw0 T ω)
    have hcube := boundedInProbability_mul (fun T ω => (huw0 T ω))
      (boundedInProbability_mul (fun T ω => (huw0 T ω)) huw huw) huw
    have hconst : ∀ c : ℝ, BoundedInProbability P fun (_ : ℕ) (_ : Ω) => c :=
      fun c => boundedInProbability_const_le c fun _ _ => le_rfl
    have t1 := boundedInProbability_mul (fun T ω => by positivity) (hconst (|L|))
      (boundedInProbability_mul huw0 (boundedInProbability_mul huw0 huw huw) huw)
    have t2 := boundedInProbability_mul (fun T ω => by positivity) (hconst ‖a‖) hv
    have t3 := boundedInProbability_mul (fun T ω => by positivity) (hconst ‖B‖)
      (boundedInProbability_add (boundedInProbability_mul hw0
        (boundedInProbability_mul hu0 (hconst 2) hu) hw)
        (boundedInProbability_mul hw0 hw hw))
    refine boundedInProbability_mono (fun T ω => ?_)
      (boundedInProbability_add (boundedInProbability_add t1 t2) t3)
    have hc : (u T ω + w T ω) ^ 3 = (u T ω + w T ω) * (u T ω + w T ω) * (u T ω + w T ω) := by ring
    rw [hc]
    have : L * ((u T ω + w T ω) * (u T ω + w T ω) * (u T ω + w T ω))
        ≤ |L| * ((u T ω + w T ω) * (u T ω + w T ω) * (u T ω + w T ω)) :=
      mul_le_mul_of_nonneg_right (le_abs_self L) (by positivity)
    have hB2 : (1 / 2) * ‖B‖ * (2 * u T ω * w T ω + w T ω ^ 2)
        ≤ ‖B‖ * (2 * u T ω * w T ω + w T ω * w T ω) := by
      have : 0 ≤ ‖B‖ * (2 * u T ω * w T ω + w T ω ^ 2) := by positivity
      nlinarith
    linarith
  refine boundedInProbability_of_le_off (fun T => {ω | r0 ≤ ‖δ1 T ω + e T ω‖})
    (prob_outside_ball δ1 e h1 he hr0) (fun T ω hω => ?_) hY
  simp only [Set.mem_ofPred_eq, not_le] at hω
  have hb := B1_remainder_bound g β0 a B hL (Real.sqrt T) (sqrt_nat_cases T) (δ1 T ω) (δ2 T ω)
    (ρ T ω) (htaylor _ (by rw [add_assoc]; exact hω))
  rw [hT3 T]
  exact hb

omit [IsProbabilityMeasure P] in
/-- A constant sequence is O_p(1). -/
theorem boundedInProbability_const (c : ℝ) : BoundedInProbability P fun (_ : ℕ) (_ : Ω) => c :=
  boundedInProbability_const_le c fun _ _ => le_rfl

/-- Mean value inequality with a Lipschitz derivative (Assumption C): if f has derivative f'
on the ball of radius rho around beta_0 and ||f'(beta) - f'(beta_0)|| <= M ||beta - beta_0||
there, then ||f(b) - f(beta_0) - f'(beta_0)(b - beta_0)|| <= M ||b - beta_0||^2 for b in the
ball. This is (3.5) of the note with its remainder bound. -/
theorem lipschitz_derivative_remainder {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (f' : E → (E →L[ℝ] F)) (β0 b : E) {ρ M : ℝ} (hM : 0 ≤ M)
    (hderiv : ∀ β ∈ Metric.ball β0 ρ, HasFDerivAt f (f' β) β)
    (hlip : ∀ β ∈ Metric.ball β0 ρ, ‖f' β - f' β0‖ ≤ M * ‖β - β0‖)
    (hb : b ∈ Metric.ball β0 ρ) :
    ‖f b - f β0 - f' β0 (b - β0)‖ ≤ M * ‖b - β0‖ ^ 2 := by
  set r := ‖b - β0‖ with hr_def
  have hr : r < ρ := by rwa [Metric.mem_ball, dist_eq_norm] at hb
  have hsub : Metric.closedBall β0 r ⊆ Metric.ball β0 ρ := Metric.closedBall_subset_ball hr
  have h := (convex_closedBall β0 r).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := f) (f' := f') (φ := f' β0) (C := M * r)
    (fun x hx => (hderiv x (hsub hx)).hasFDerivWithinAt)
    (fun x hx => (hlip x (hsub hx)).trans (by
      gcongr
      rwa [Metric.mem_closedBall, dist_eq_norm] at hx))
    (Metric.mem_closedBall_self (norm_nonneg _))
    (by rw [Metric.mem_closedBall, dist_eq_norm])
  calc _ ≤ M * r * ‖b - β0‖ := h
    _ = M * ‖b - β0‖ ^ 2 := by rw [hr_def]; ring

/-- Deterministic bound behind B3'(a), also used when R_T(beta_0) -> R only in probability.
With x = delta_1 + e, s = sqrt(T) in {0} or [1, infinity), Hb = H_T(betahat),
H0 = H_T(beta_0), Rt = R_T(beta_0) and ||Hb - H0 - Rt x|| <= Mb ||x||^2,
s^3 ||(Hb - H) x - (H0 - H) delta_1 - R delta_1 delta_1|| <= g0 w + dr u^2 + ||Rt|| u w
+ ||Rt|| w (u + w) + Mb (u + w)^3, with u = s ||delta_1||, w = s^2 ||e||,
g0 = s ||H0 - H|| and dr = s ||Rt - R||. -/
theorem B3_remainder_bound_norm (s : ℝ) (hs : s = 0 ∨ 1 ≤ s) (δ1 e : E)
    (Hb H0 H : E →L[ℝ] E) (Rt R : E →L[ℝ] E →L[ℝ] E) {Mb : ℝ} (hMb : 0 ≤ Mb)
    (hr : ‖Hb - H0 - Rt (δ1 + e)‖ ≤ Mb * ‖δ1 + e‖ ^ 2) :
    s ^ 3 * ‖(Hb - H) (δ1 + e) - (H0 - H) δ1 - R δ1 δ1‖
      ≤ (s * ‖H0 - H‖) * (s ^ 2 * ‖e‖) + (s * ‖Rt - R‖) * (s * ‖δ1‖) ^ 2
        + ‖Rt‖ * (s * ‖δ1‖) * (s ^ 2 * ‖e‖)
        + ‖Rt‖ * (s ^ 2 * ‖e‖) * (s * ‖δ1‖ + s ^ 2 * ‖e‖)
        + Mb * (s * ‖δ1‖ + s ^ 2 * ‖e‖) ^ 3 := by
  rcases hs with h0 | hs1
  · subst h0; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
      mul_zero, add_zero]; positivity
  have hs0 : 0 ≤ s := by linarith
  set x := δ1 + e with hx
  set r := Hb - H0 - Rt x with hr_def
  -- (Hb - H) x - (H0 - H) delta_1 - R delta_1 delta_1
  --   = (H0 - H) e + (Rt - R) delta_1 delta_1 + Rt delta_1 e + Rt e x + r x.
  have hsplit : (Hb - H) x - (H0 - H) δ1 - R δ1 δ1
      = (H0 - H) e + (Rt - R) δ1 δ1 + Rt δ1 e + Rt e x + r x := by
    have hHb : Hb = H0 + Rt x + r := by rw [hr_def]; abel
    rw [hHb, hx]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, map_add, map_sub]
    abel
  have hsx : s * ‖x‖ ≤ s * ‖δ1‖ + s ^ 2 * ‖e‖ := scaled_sum_le s (Or.inr hs1) δ1 e
  have hnorm : ‖(Hb - H) x - (H0 - H) δ1 - R δ1 δ1‖
      ≤ ‖H0 - H‖ * ‖e‖ + ‖Rt - R‖ * ‖δ1‖ * ‖δ1‖ + ‖Rt‖ * ‖δ1‖ * ‖e‖ + ‖Rt‖ * ‖e‖ * ‖x‖
        + Mb * ‖x‖ ^ 2 * ‖x‖ := by
    rw [hsplit]
    have t1 := (H0 - H).le_opNorm e
    have t2 := (Rt - R).le_opNorm₂ δ1 δ1
    have t3 := Rt.le_opNorm₂ δ1 e
    have t4 := Rt.le_opNorm₂ e x
    have t5 : ‖r x‖ ≤ Mb * ‖x‖ ^ 2 * ‖x‖ :=
      (r.le_opNorm x).trans (mul_le_mul_of_nonneg_right hr (norm_nonneg _))
    calc _ ≤ ‖(H0 - H) e‖ + ‖(Rt - R) δ1 δ1‖ + ‖Rt δ1 e‖ + ‖Rt e x‖ + ‖r x‖ := by
          refine (norm_add_le _ _).trans ?_
          gcongr
          refine (norm_add_le _ _).trans ?_
          gcongr
          refine (norm_add_le _ _).trans ?_
          gcongr
          exact norm_add_le _ _
      _ ≤ _ := by linarith
  -- Multiply by s^3 and regroup into the O_p(1) quantities.
  calc s ^ 3 * ‖(Hb - H) x - (H0 - H) δ1 - R δ1 δ1‖
      ≤ s ^ 3 * (‖H0 - H‖ * ‖e‖ + ‖Rt - R‖ * ‖δ1‖ * ‖δ1‖ + ‖Rt‖ * ‖δ1‖ * ‖e‖
        + ‖Rt‖ * ‖e‖ * ‖x‖ + Mb * ‖x‖ ^ 2 * ‖x‖) := by gcongr
    _ = (s * ‖H0 - H‖) * (s ^ 2 * ‖e‖) + (s * ‖Rt - R‖) * (s * ‖δ1‖) ^ 2
        + ‖Rt‖ * (s * ‖δ1‖) * (s ^ 2 * ‖e‖) + ‖Rt‖ * (s ^ 2 * ‖e‖) * (s * ‖x‖)
        + Mb * (s * ‖x‖) ^ 3 := by ring
    _ ≤ _ := by
        have h3 : (s * ‖x‖) ^ 3 ≤ (s * ‖δ1‖ + s ^ 2 * ‖e‖) ^ 3 :=
          pow_le_pow_left₀ (by positivity) hsx 3
        have hB : ‖Rt‖ * (s ^ 2 * ‖e‖) * (s * ‖x‖)
            ≤ ‖Rt‖ * (s ^ 2 * ‖e‖) * (s * ‖δ1‖ + s ^ 2 * ‖e‖) := by gcongr
        have hC : Mb * (s * ‖x‖) ^ 3 ≤ Mb * (s * ‖δ1‖ + s ^ 2 * ‖e‖) ^ 3 :=
          mul_le_mul_of_nonneg_left h3 hMb
        linarith

/-- Deterministic bound behind B3'(a): `B3_remainder_bound_norm` with
||Rt|| <= ||R|| + dr, which holds for s >= 1. -/
theorem B3_remainder_bound (s : ℝ) (hs : s = 0 ∨ 1 ≤ s) (δ1 e : E)
    (Hb H0 H : E →L[ℝ] E) (Rt R : E →L[ℝ] E →L[ℝ] E) {Mb : ℝ} (hMb : 0 ≤ Mb)
    (hr : ‖Hb - H0 - Rt (δ1 + e)‖ ≤ Mb * ‖δ1 + e‖ ^ 2) :
    s ^ 3 * ‖(Hb - H) (δ1 + e) - (H0 - H) δ1 - R δ1 δ1‖
      ≤ (s * ‖H0 - H‖) * (s ^ 2 * ‖e‖) + (s * ‖Rt - R‖) * (s * ‖δ1‖) ^ 2
        + (‖R‖ + s * ‖Rt - R‖) * (s * ‖δ1‖) * (s ^ 2 * ‖e‖)
        + (‖R‖ + s * ‖Rt - R‖) * (s ^ 2 * ‖e‖) * (s * ‖δ1‖ + s ^ 2 * ‖e‖)
        + Mb * (s * ‖δ1‖ + s ^ 2 * ‖e‖) ^ 3 := by
  have hb := B3_remainder_bound_norm s hs δ1 e Hb H0 H Rt R hMb hr
  rcases hs with h0 | hs1
  · subst h0; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
      mul_zero, add_zero]; positivity
  have hs0 : 0 ≤ s := by linarith
  have hRt : ‖Rt‖ ≤ ‖R‖ + s * ‖Rt - R‖ := by
    have := norm_le_insert' Rt R
    nlinarith [norm_nonneg (Rt - R)]
  have hA : ‖Rt‖ * (s * ‖δ1‖) * (s ^ 2 * ‖e‖)
      ≤ (‖R‖ + s * ‖Rt - R‖) * (s * ‖δ1‖) * (s ^ 2 * ‖e‖) := by gcongr
  have hB : ‖Rt‖ * (s ^ 2 * ‖e‖) * (s * ‖δ1‖ + s ^ 2 * ‖e‖)
      ≤ (‖R‖ + s * ‖Rt - R‖) * (s ^ 2 * ‖e‖) * (s * ‖δ1‖ + s ^ 2 * ‖e‖) := by gcongr
  linarith

/-- B3'(a), the vector form of (3.6) summed over c: with betahat = beta_0 + delta_1 + e,
T^(3/2) ||(H_T(betahat) - H)(betahat - beta_0) - (H_T(beta_0) - H) delta_1 - R delta_1 delta_1||
is O_p(1). Hypotheses, those of Proposition A.1(a) of the full document: H_T has derivative
R_T on the ball of radius rho around beta_0 with
||R_T(beta) - R_T(beta_0)|| <= Mbar_T ||beta - beta_0|| and Mbar_T = O_p(1) (Assumption C),
root-T consistency sqrt(T) ||betahat - beta_0|| = O_p(1), the expansion (1.1) in the form
T ||e|| = O_p(1), and sqrt(T) ||H_T(beta_0) - H|| and sqrt(T) ||R_T(beta_0) - R|| O_p(1). -/
theorem B3_expansion_remainder (Hfun : ℕ → Ω → E → (E →L[ℝ] E))
    (Rfun : ℕ → Ω → E → (E →L[ℝ] E →L[ℝ] E)) (H : E →L[ℝ] E) (R : E →L[ℝ] E →L[ℝ] E)
    (β0 : E) {ρ : ℝ} (hρ : 0 < ρ) (Mbar : ℕ → Ω → ℝ) (hM0 : ∀ T ω, 0 ≤ Mbar T ω)
    (hMbound : BoundedInProbability P Mbar)
    (hderiv : ∀ T ω, ∀ β ∈ Metric.ball β0 ρ, HasFDerivAt (Hfun T ω) (Rfun T ω β) β)
    (hlip : ∀ T ω, ∀ β ∈ Metric.ball β0 ρ,
      ‖Rfun T ω β - Rfun T ω β0‖ ≤ Mbar T ω * ‖β - β0‖)
    (δ1 e : ℕ → Ω → E)
    (hcons : BoundedInProbability P fun T ω => Real.sqrt T * ‖δ1 T ω + e T ω‖)
    (he : BoundedInProbability P fun T ω => (T : ℝ) * ‖e T ω‖)
    (hG0 : BoundedInProbability P fun T ω => Real.sqrt T * ‖Hfun T ω β0 - H‖)
    (hR0 : BoundedInProbability P fun T ω => Real.sqrt T * ‖Rfun T ω β0 - R‖) :
    BoundedInProbability P fun T ω => (T : ℝ) * Real.sqrt T *
      ‖(Hfun T ω (β0 + (δ1 T ω + e T ω)) - H) (δ1 T ω + e T ω)
        - (Hfun T ω β0 - H) (δ1 T ω) - R (δ1 T ω) (δ1 T ω)‖ := by
  have h1 := bounded_scaled_delta1 δ1 e hcons he
  have hT3 : ∀ T : ℕ, (T : ℝ) * Real.sqrt T = Real.sqrt T ^ 3 := fun T => by
    linear_combination (-Real.sqrt T) * (Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) T))
  have hT2 : ∀ T : ℕ, (T : ℝ) = Real.sqrt T ^ 2 := fun T =>
    (Real.sq_sqrt (Nat.cast_nonneg T)).symm
  set u : ℕ → Ω → ℝ := fun T ω => Real.sqrt T * ‖δ1 T ω‖
  set w : ℕ → Ω → ℝ := fun T ω => Real.sqrt T ^ 2 * ‖e T ω‖
  set g0 : ℕ → Ω → ℝ := fun T ω => Real.sqrt T * ‖Hfun T ω β0 - H‖
  set dr : ℕ → Ω → ℝ := fun T ω => Real.sqrt T * ‖Rfun T ω β0 - R‖
  have hw : BoundedInProbability P w :=
    boundedInProbability_mono (fun T ω => by simp only [w]; rw [← hT2 T]) he
  have hu0 : ∀ T ω, 0 ≤ u T ω := fun T ω => by positivity
  have hw0 : ∀ T ω, 0 ≤ w T ω := fun T ω => by positivity
  have hdr0 : ∀ T ω, 0 ≤ dr T ω := fun T ω => by positivity
  have huw0 : ∀ T ω, 0 ≤ u T ω + w T ω := fun T ω => add_nonneg (hu0 T ω) (hw0 T ω)
  have hc0 : ∀ T ω, 0 ≤ ‖R‖ + dr T ω := fun T ω => by positivity
  have huw := boundedInProbability_add h1 hw
  have hc := boundedInProbability_add (boundedInProbability_const ‖R‖) hR0
  -- The dominating polynomial is O_p(1), term by term.
  have hY : BoundedInProbability P fun T ω => g0 T ω * w T ω + dr T ω * (u T ω * u T ω)
      + (‖R‖ + dr T ω) * u T ω * w T ω + (‖R‖ + dr T ω) * w T ω * (u T ω + w T ω)
      + Mbar T ω * ((u T ω + w T ω) * (u T ω + w T ω) * (u T ω + w T ω)) := by
    have t1 := boundedInProbability_mul hw0 hG0 hw
    have t2 := boundedInProbability_mul (fun T ω => mul_nonneg (hu0 T ω) (hu0 T ω)) hR0
      (boundedInProbability_mul hu0 h1 h1)
    have t3 := boundedInProbability_mul hw0 (boundedInProbability_mul hu0 hc h1) hw
    have t4 := boundedInProbability_mul huw0 (boundedInProbability_mul hw0 hc hw) huw
    have t5 := boundedInProbability_mul (fun T ω => by positivity) hMbound
      (boundedInProbability_mul huw0 (boundedInProbability_mul huw0 huw huw) huw)
    exact boundedInProbability_add (boundedInProbability_add (boundedInProbability_add
      (boundedInProbability_add t1 t2) t3) t4) t5
  refine boundedInProbability_of_le_off (fun T => {ω | ρ ≤ ‖δ1 T ω + e T ω‖})
    (prob_outside_ball δ1 e h1 he hρ) (fun T ω hω => ?_) hY
  simp only [Set.mem_ofPred_eq, not_le] at hω
  have hball : β0 + (δ1 T ω + e T ω) ∈ Metric.ball β0 ρ := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hω
  have hrem := lipschitz_derivative_remainder (Hfun T ω) (Rfun T ω) β0 _ (hM0 T ω)
    (hderiv T ω) (hlip T ω) hball
  rw [add_sub_cancel_left] at hrem
  have hb := B3_remainder_bound (Real.sqrt T) (sqrt_nat_cases T) (δ1 T ω) (e T ω)
    (Hfun T ω (β0 + (δ1 T ω + e T ω))) (Hfun T ω β0) H (Rfun T ω β0) R (hM0 T ω) hrem
  rw [hT3 T]
  refine hb.trans (le_of_eq ?_)
  simp only [u, w, g0, dr]
  ring

/-- B3'(a) with property (P1), R_T(beta_0) -> R in probability, in place of the rate
sqrt(T) ||R_T(beta_0) - R|| = O_p(1): the remainder of (A.4) is then o_p(T^-1), that is
T ||(H_T(betahat) - H)(betahat - beta_0) - (H_T(beta_0) - H) delta_1 - R delta_1 delta_1|| -> 0
in probability. This is the form Proposition A.1(b) uses
(`B3_exact_covariance_of_uniformlyIntegrable`,
hypothesis `hrem`). The other hypotheses are those of `B3_expansion_remainder`. -/
theorem B3_expansion_remainder_of_tendsto (Hfun : ℕ → Ω → E → (E →L[ℝ] E))
    (Rfun : ℕ → Ω → E → (E →L[ℝ] E →L[ℝ] E)) (H : E →L[ℝ] E) (R : E →L[ℝ] E →L[ℝ] E)
    (β0 : E) {ρ : ℝ} (hρ : 0 < ρ) (Mbar : ℕ → Ω → ℝ) (hM0 : ∀ T ω, 0 ≤ Mbar T ω)
    (hMbound : BoundedInProbability P Mbar)
    (hderiv : ∀ T ω, ∀ β ∈ Metric.ball β0 ρ, HasFDerivAt (Hfun T ω) (Rfun T ω β) β)
    (hlip : ∀ T ω, ∀ β ∈ Metric.ball β0 ρ,
      ‖Rfun T ω β - Rfun T ω β0‖ ≤ Mbar T ω * ‖β - β0‖)
    (δ1 e : ℕ → Ω → E)
    (hcons : BoundedInProbability P fun T ω => Real.sqrt T * ‖δ1 T ω + e T ω‖)
    (he : BoundedInProbability P fun T ω => (T : ℝ) * ‖e T ω‖)
    (hG0 : BoundedInProbability P fun T ω => Real.sqrt T * ‖Hfun T ω β0 - H‖)
    (hR0 : TendstoInMeasure P (fun T ω => ‖Rfun T ω β0 - R‖) atTop 0) :
    TendstoInMeasure P (fun (T : ℕ) ω => (T : ℝ) *
      ‖(Hfun T ω (β0 + (δ1 T ω + e T ω)) - H) (δ1 T ω + e T ω)
        - (Hfun T ω β0 - H) (δ1 T ω) - R (δ1 T ω) (δ1 T ω)‖) atTop 0 := by
  have h1 := bounded_scaled_delta1 δ1 e hcons he
  have hT2 : ∀ T : ℕ, (T : ℝ) = Real.sqrt T ^ 2 := fun T =>
    (Real.sq_sqrt (Nat.cast_nonneg T)).symm
  set u : ℕ → Ω → ℝ := fun T ω => Real.sqrt T * ‖δ1 T ω‖
  set w : ℕ → Ω → ℝ := fun T ω => Real.sqrt T ^ 2 * ‖e T ω‖
  set g0 : ℕ → Ω → ℝ := fun T ω => Real.sqrt T * ‖Hfun T ω β0 - H‖
  set r0 : ℕ → Ω → ℝ := fun T ω => ‖Rfun T ω β0 - R‖
  set rt : ℕ → Ω → ℝ := fun T ω => ‖Rfun T ω β0‖
  have hw : BoundedInProbability P w :=
    boundedInProbability_mono (fun T ω => by simp only [w]; rw [← hT2 T]) he
  have hu0 : ∀ T ω, 0 ≤ u T ω := fun T ω => by positivity
  have hw0 : ∀ T ω, 0 ≤ w T ω := fun T ω => by positivity
  have hr00 : ∀ T ω, 0 ≤ r0 T ω := fun T ω => by simp only [r0]; positivity
  have hrt0 : ∀ T ω, 0 ≤ rt T ω := fun T ω => by simp only [rt]; positivity
  have huw0 : ∀ T ω, 0 ≤ u T ω + w T ω := fun T ω => add_nonneg (hu0 T ω) (hw0 T ω)
  have huw := boundedInProbability_add h1 hw
  -- ||R_T(beta_0)|| <= ||R|| + ||R_T(beta_0) - R||, which is O_p(1).
  have hrt : BoundedInProbability P rt :=
    boundedInProbability_mono
      (fun T ω => by simp only [rt, r0]; exact norm_le_insert' (Rfun T ω β0) R)
      (boundedInProbability_add (boundedInProbability_const ‖R‖)
        (boundedInProbability_mono (fun T ω => le_abs_self _)
          (boundedInProbability_of_tendstoInMeasure hR0)))
  -- Y_T = g0 w + ||R_T(beta_0)|| u w + ||R_T(beta_0)|| w (u + w) + Mbar (u + w)^3 is O_p(1).
  set Y : ℕ → Ω → ℝ := fun T ω => g0 T ω * w T ω + rt T ω * u T ω * w T ω
    + rt T ω * w T ω * (u T ω + w T ω)
    + Mbar T ω * ((u T ω + w T ω) * (u T ω + w T ω) * (u T ω + w T ω))
  have hY0 : ∀ T ω, 0 ≤ Y T ω := fun T ω => by
    have := hM0 T ω; have := hu0 T ω; have := hw0 T ω; have := hrt0 T ω
    simp only [Y, g0]; positivity
  have hY : BoundedInProbability P Y := by
    have t1 := boundedInProbability_mul hw0 hG0 hw
    have t3 := boundedInProbability_mul hw0 (boundedInProbability_mul hu0 hrt h1) hw
    have t4 := boundedInProbability_mul huw0 (boundedInProbability_mul hw0 hrt hw) huw
    have t5 := boundedInProbability_mul (fun T ω => by positivity) hMbound
      (boundedInProbability_mul huw0 (boundedInProbability_mul huw0 huw huw) huw)
    exact boundedInProbability_add (boundedInProbability_add (boundedInProbability_add t1 t3)
      t4) t5
  -- r0 u^2 -> 0, since r0 -> 0 and u^2 = O_p(1).
  have hA : TendstoInMeasure P (fun T ω => r0 T ω * (u T ω * u T ω)) atTop 0 :=
    tendstoInMeasure_mul_bounded hR0 (boundedInProbability_mono
      (fun T ω => le_of_eq (abs_of_nonneg (mul_nonneg (hu0 T ω) (hu0 T ω))))
      (boundedInProbability_mul hu0 h1 h1))
  -- Y / sqrt(T) -> 0, since Y = O_p(1).
  have hB : TendstoInMeasure P (fun T ω => Y T ω / Real.sqrt T) atTop 0 := by
    refine tendstoInMeasure_of_rootT_bounded
      (fun T ω => div_nonneg (hY0 T ω) (Real.sqrt_nonneg _))
      (boundedInProbability_mono (fun T ω => ?_) hY)
    rcases sqrt_nat_cases T with h0 | hs1
    · rw [h0, zero_mul]; exact hY0 T ω
    · rw [mul_div_cancel₀ _ (by linarith)]
  -- Off the event that betahat is outside the ball, T ||rem|| <= r0 u^2 + Y / sqrt(T).
  refine tendstoInMeasure_of_le_off (fun T => {ω | ρ ≤ ‖δ1 T ω + e T ω‖})
    (prob_outside_ball δ1 e h1 he hρ) (fun T ω => by positivity) (fun T ω hω => ?_)
    (tendstoInMeasure_add hA hB)
  simp only [Set.mem_ofPred_eq, not_le] at hω
  have hball : β0 + (δ1 T ω + e T ω) ∈ Metric.ball β0 ρ := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hω
  have hrem := lipschitz_derivative_remainder (Hfun T ω) (Rfun T ω) β0 _ (hM0 T ω)
    (hderiv T ω) (hlip T ω) hball
  rw [add_sub_cancel_left] at hrem
  set N := ‖(Hfun T ω (β0 + (δ1 T ω + e T ω)) - H) (δ1 T ω + e T ω)
    - (Hfun T ω β0 - H) (δ1 T ω) - R (δ1 T ω) (δ1 T ω)‖ with hN
  have hN0 : 0 ≤ N := norm_nonneg _
  rcases sqrt_nat_cases T with h0 | hs1
  · have hT0 : (T : ℝ) = 0 := by rw [hT2 T, h0]; ring
    rw [hT0, zero_mul]
    have := hY0 T ω
    have := mul_nonneg (hr00 T ω) (mul_nonneg (hu0 T ω) (hu0 T ω))
    positivity
  have hs0 : 0 < Real.sqrt T := by linarith
  have hb := B3_remainder_bound_norm (Real.sqrt T) (Or.inr hs1) (δ1 T ω) (e T ω)
    (Hfun T ω (β0 + (δ1 T ω + e T ω))) (Hfun T ω β0) H (Rfun T ω β0) R (hM0 T ω) hrem
  have key : Real.sqrt T ^ 3 * N
      ≤ Real.sqrt T * (r0 T ω * (u T ω * u T ω)) + Y T ω := by
    refine hb.trans (le_of_eq ?_)
    simp only [Y, u, w, g0, r0, rt]
    ring
  calc (T : ℝ) * N = Real.sqrt T ^ 3 * N / Real.sqrt T := by
        rw [eq_div_iff hs0.ne']; linear_combination (Real.sqrt T * N) * hT2 T
    _ ≤ (Real.sqrt T * (r0 T ω * (u T ω * u T ω)) + Y T ω) / Real.sqrt T :=
        div_le_div_of_nonneg_right key hs0.le
    _ = r0 T ω * (u T ω * u T ω) + Y T ω / Real.sqrt T := by field_simp

end Bias
