import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
Section 3 of docs/new_theory_for_validation.md: the exact algebra and linearity steps of
the bias of the simulated IRF (items B2, B4, B5, B6).

The expansion (1.1)-(1.3) and the covariance identity (3.4) are taken as hypotheses here:
B3 holds only in the approximate-moment sense and is not formalized. What is checked is
that (3.2), (3.7), (3.8), the scaling invariance and the OLS special case follow from them.

How the note's objects appear here:
- Vectors in R^p are functions from `Fin p` to the reals, p x p matrices are
  `Matrix (Fin p) (Fin p)`, and the third-order array R_acd is a function of three indices.
  `mulVec` (written as a star with subscript v) is the product of a matrix and a vector,
  `dotProduct` the inner product u'v.
- `A` stands for H^{-1}. Nothing below needs A to be an inverse except B5, which uses H.
- The random vector named delta is delta_1, and the random matrix `V` is H_T(beta_0) - H.
- `contract R S` is R o Sigma; Sigma = E delta_1 delta_1' is written as the matrix of
  integrals of delta_c delta_d.
- `grad_g` and `hess_g` are the gradient and Hessian of g at beta_0, `C` is the vector in (3.3).
-/

open MeasureTheory Matrix Finset

namespace Bias

variable {p : ℕ}

/-- (R o Sigma)_a = sum_{c,d} R_acd Sigma_cd, the contraction in Section 0. -/
def contract (R : Fin p → Fin p → Fin p → ℝ) (S : Matrix (Fin p) (Fin p) ℝ) : Fin p → ℝ :=
  fun a => ∑ c, ∑ d, R a c d * S c d

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Expectation commutes with a fixed matrix: E[(A f)_i] = (A E f)_i. -/
theorem integral_mulVec (A : Matrix (Fin p) (Fin p) ℝ) (f : Ω → Fin p → ℝ)
    (hf : ∀ a, Integrable (fun ω => f ω a) P) (i : Fin p) :
    ∫ ω, (A *ᵥ f ω) i ∂P = (A *ᵥ fun a => ∫ ω, f ω a ∂P) i := by
  simp only [mulVec, dotProduct]
  rw [integral_finsetSum _ (fun a _ => (hf a).const_mul _)]
  simp [integral_const_mul]

/-- E[R[delta (x) delta]]_a = (R o Sigma)_a with Sigma_cd = E[delta_c delta_d]. -/
theorem integral_quadratic_form (R : Fin p → Fin p → Fin p → ℝ) (δ : Ω → Fin p → ℝ)
    (hδ : ∀ c, MemLp (fun ω => δ ω c) 2 P) (a : Fin p) :
    ∫ ω, ∑ c, ∑ d, R a c d * (δ ω c * δ ω d) ∂P
      = contract R (Matrix.of fun c d => ∫ ω, δ ω c * δ ω d ∂P) a := by
  have hint : ∀ c d, Integrable (fun ω => δ ω c * δ ω d) P :=
    fun c d => (hδ c).integrable_mul (hδ d)
  rw [integral_finsetSum _ (fun c _ => integrable_finsetSum _ (fun d _ => (hint c d).const_mul _))]
  simp only [contract, of_apply]
  refine sum_congr rfl fun c _ => ?_
  rw [integral_finsetSum _ (fun d _ => (hint c d).const_mul _)]
  simp [integral_const_mul]

/-- R[delta (x) delta]_a is integrable when each delta_c has a finite second moment. -/
theorem integrable_quadratic_form (R : Fin p → Fin p → Fin p → ℝ) (δ : Ω → Fin p → ℝ)
    (hδ : ∀ c, MemLp (fun ω => δ ω c) 2 P) (a : Fin p) :
    Integrable (fun ω => ∑ c, ∑ d, R a c d * (δ ω c * δ ω d)) P :=
  integrable_finsetSum _ fun c _ => integrable_finsetSum _ fun d _ =>
    ((hδ c).integrable_mul (hδ d)).const_mul _

/-- B2, eq. (3.2): E[-1/2 A R[delta_1 (x) delta_1]] = -1/2 A v with v = R o Sigma. -/
theorem B2_second_term (A : Matrix (Fin p) (Fin p) ℝ) (R : Fin p → Fin p → Fin p → ℝ)
    (δ : Ω → Fin p → ℝ) (hδ : ∀ c, MemLp (fun ω => δ ω c) 2 P) (i : Fin p) :
    ∫ ω, (-(1 / 2 : ℝ) • (A *ᵥ fun a => ∑ c, ∑ d, R a c d * (δ ω c * δ ω d))) i ∂P
      = (-(1 / 2 : ℝ) • (A *ᵥ contract R (Matrix.of fun c d => ∫ ω, δ ω c * δ ω d ∂P))) i := by
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [integral_const_mul, integral_mulVec A _ (integrable_quadratic_form R δ hδ)]
  congr 2
  ext a
  exact integral_quadratic_form R δ hδ a

/-- B4, eq. (3.7). delta_2 = -A (H_T - H) delta_1 - 1/2 A R[delta_1 (x) delta_1] as in (1.3),
with V = H_T(beta_0) - H. Given (3.4) without its remainder, E[(V delta_1)_a] = C_a - v_a,
the expectation of delta_2 is -A C + 1/2 A v. -/
theorem B4_mean_delta2 (A : Matrix (Fin p) (Fin p) ℝ) (R : Fin p → Fin p → Fin p → ℝ)
    (V : Ω → Matrix (Fin p) (Fin p) ℝ) (δ : Ω → Fin p → ℝ)
    (hδ : ∀ c, MemLp (fun ω => δ ω c) 2 P)
    (hVδ : ∀ a, Integrable (fun ω => (V ω *ᵥ δ ω) a) P) (C : Fin p → ℝ)
    (h34 : ∀ a, ∫ ω, (V ω *ᵥ δ ω) a ∂P
      = C a - contract R (Matrix.of fun c d => ∫ ω, δ ω c * δ ω d ∂P) a)
    (i : Fin p) :
    ∫ ω, (-(A *ᵥ (V ω *ᵥ δ ω)) - (1 / 2 : ℝ) • (A *ᵥ fun a => ∑ c, ∑ d, R a c d * (δ ω c * δ ω d))) i ∂P
      = (-(A *ᵥ C) + (1 / 2 : ℝ) • (A *ᵥ contract R (Matrix.of fun c d => ∫ ω, δ ω c * δ ω d ∂P))) i := by
  -- Take expectations through the fixed matrix A in both terms of (1.3), then substitute
  -- (3.4) for E[V delta_1] and B2 for E[R[delta_1 (x) delta_1]].
  set v := contract R (Matrix.of fun c d => ∫ ω, δ ω c * δ ω d ∂P)
  have h1 : Integrable (fun ω => (A *ᵥ (V ω *ᵥ δ ω)) i) P := by
    simp only [mulVec, dotProduct]
    exact integrable_finsetSum _ fun a _ => (hVδ a).const_mul _
  have h2 : Integrable (fun ω => (A *ᵥ fun a => ∑ c, ∑ d, R a c d * (δ ω c * δ ω d)) i) P := by
    simp only [mulVec, dotProduct]
    exact integrable_finsetSum _ fun a _ => (integrable_quadratic_form R δ hδ a).const_mul _
  simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  have h1n : Integrable (fun ω => -(A *ᵥ (V ω *ᵥ δ ω)) i) P := h1.neg
  have h2c : Integrable
      (fun ω => 1 / 2 * (A *ᵥ fun a => ∑ c, ∑ d, R a c d * (δ ω c * δ ω d)) i) P :=
    h2.const_mul _
  rw [integral_sub h1n h2c, integral_neg, integral_const_mul,
    integral_mulVec A _ hVδ, integral_mulVec A _ (integrable_quadratic_form R δ hδ)]
  have hC : (fun a => ∫ ω, (V ω *ᵥ δ ω) a ∂P) = C - v := by ext a; simp [h34, v]
  have hv : (fun a => ∫ ω, ∑ c, ∑ d, R a c d * (δ ω c * δ ω d) ∂P) = v := by
    ext a; exact integral_quadratic_form R δ hδ a
  rw [hC, hv, mulVec_sub]
  simp only [Pi.sub_apply]
  ring

/-- B4, eq. (3.7) as stated in the note: -A (C - v) - 1/2 A v = -A C + 1/2 A v. -/
theorem B4_algebra (A : Matrix (Fin p) (Fin p) ℝ) (C v : Fin p → ℝ) :
    -(A *ᵥ (C - v)) - (1 / 2 : ℝ) • (A *ᵥ v) = -(A *ᵥ C) + (1 / 2 : ℝ) • (A *ᵥ v) := by
  rw [mulVec_sub]
  ext i
  simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- B4, eq. (3.8): substituting (3.7) into (3.1),
grad g . E delta_2 + 1/2 tr(hess g Sigma) = grad g . A (1/2 v - C) + 1/2 tr(hess g Sigma). -/
theorem B4_bias_formula (A : Matrix (Fin p) (Fin p) ℝ) (C v grad_g : Fin p → ℝ)
    (hess_g S : Matrix (Fin p) (Fin p) ℝ) :
    grad_g ⬝ᵥ (-(A *ᵥ C) + (1 / 2 : ℝ) • (A *ᵥ v)) + (1 / 2) * trace (hess_g * S)
      = grad_g ⬝ᵥ (A *ᵥ ((1 / 2 : ℝ) • v - C)) + (1 / 2) * trace (hess_g * S) := by
  congr 1
  rw [mulVec_sub, mulVec_smul]
  congr 1
  ext i
  simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply]
  ring

/-- (lam M)^{-1} = lam^{-1} M^{-1} for a nonzero scalar lam and an invertible matrix M. Used
for the scaling in B5 and for Hhat_d = X'X / n in Section 4. -/
theorem inv_smul_of_ne_zero (M : Matrix (Fin p) (Fin p) ℝ) (hM : IsUnit M.det) (lam : ℝ)
    (hlam : lam ≠ 0) : (lam • M)⁻¹ = lam⁻¹ • M⁻¹ := by
  simpa [Units.smul_def] using Matrix.inv_smul' M (Units.mk0 lam hlam) hM

/-- B5: scaling the criterion by lambda multiplies H, R, C and v by lambda. The quantity
H^{-1} (1/2 v - C) in (3.8) is unchanged, and so is delta_1 = -H^{-1} s_T. -/
theorem B5_scaling_invariance (H : Matrix (Fin p) (Fin p) ℝ) (hH : IsUnit H.det)
    (lam : ℝ) (hlam : lam ≠ 0) (C v s : Fin p → ℝ) :
    (lam • H)⁻¹ *ᵥ ((1 / 2 : ℝ) • (lam • v) - lam • C) = H⁻¹ *ᵥ ((1 / 2 : ℝ) • v - C) ∧
    (lam • H)⁻¹ *ᵥ (lam • s) = H⁻¹ *ᵥ s := by
  -- Both claims are (lam H)^{-1} (lam w) = H^{-1} w, for w = v/2 - C and for w = s.
  have key : ∀ w : Fin p → ℝ, (lam • H)⁻¹ *ᵥ (lam • w) = H⁻¹ *ᵥ w := by
    intro w
    rw [inv_smul_of_ne_zero H hH lam hlam, smul_mulVec, mulVec_smul, smul_smul,
      inv_mul_cancel₀ hlam, one_smul]
  refine ⟨?_, key s⟩
  have : (1 / 2 : ℝ) • (lam • v) - lam • C = lam • ((1 / 2 : ℝ) • v - C) := by
    rw [smul_sub, smul_comm]
  rw [this, key]

/-- B5: v = R o Sigma is linear in R. -/
theorem B5_contract_scales (R : Fin p → Fin p → Fin p → ℝ) (S : Matrix (Fin p) (Fin p) ℝ)
    (lam : ℝ) : contract (fun a c d => lam * R a c d) S = lam • contract R S := by
  ext a
  simp only [contract, Pi.smul_apply, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
  ring

/-- Covariance written out: Cov(X, Y) = E[(X - E X)(Y - E Y)]. -/
noncomputable def cov (X Y : Ω → ℝ) (P : Measure Ω) : ℝ :=
  ∫ ω, (X ω - ∫ ω', X ω' ∂P) * (Y ω - ∫ ω', Y ω' ∂P) ∂P

/-- B5: C_a = sum_c Cov(H_T(betahat)_ac, betahat_c) is multiplied by lambda when H_T is,
while betahat does not change (the root of lambda s_T is the root of s_T). -/
theorem B5_C_scales (Hhat : Ω → Matrix (Fin p) (Fin p) ℝ) (βhat : Ω → Fin p → ℝ)
    (lam : ℝ) (a : Fin p) :
    ∑ c, cov (fun ω => lam * Hhat ω a c) (fun ω => βhat ω c) P
      = lam * ∑ c, cov (fun ω => Hhat ω a c) (fun ω => βhat ω c) P := by
  rw [mul_sum]
  refine sum_congr rfl fun c _ => ?_
  have hm : ∫ ω, lam * Hhat ω a c ∂P = lam * ∫ ω, Hhat ω a c ∂P := integral_const_mul lam _
  show ∫ ω, (lam * Hhat ω a c - ∫ ω', lam * Hhat ω' a c ∂P) * (βhat ω c - ∫ ω', βhat ω' c ∂P) ∂P
    = lam * ∫ ω, (Hhat ω a c - ∫ ω', Hhat ω' a c ∂P) * (βhat ω c - ∫ ω', βhat ω' c ∂P) ∂P
  rw [hm, ← integral_const_mul lam
    (fun ω => (Hhat ω a c - ∫ ω', Hhat ω' a c ∂P) * (βhat ω c - ∫ ω', βhat ω' c ∂P))]
  congr 1
  funext ω
  ring

/-- B6, OLS. With s_T(beta) = (1/T) sum_t x_t (x_t' beta - y_t), the score is affine:
s_T(beta) = H_T beta - c with H_T = (1/T) sum_t x_t x_t'. -/
theorem B6_ols_score_affine (T : ℕ) (x : Fin T → Fin p → ℝ) (y : Fin T → ℝ) (β : Fin p → ℝ) :
    ((1 / (T : ℝ)) • ∑ t, (x t ⬝ᵥ β - y t) • x t)
      = ((1 / (T : ℝ)) • ∑ t, vecMulVec (x t) (x t)) *ᵥ β - (1 / (T : ℝ)) • ∑ t, y t • x t := by
  ext a
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Finset.sum_apply, smul_mulVec,
    sum_mulVec]
  simp only [mulVec, dotProduct, vecMulVec_apply]
  rw [← mul_sub, ← sum_sub_distrib]
  congr 1
  refine sum_congr rfl fun t _ => ?_
  rw [sub_mul, sum_mul]
  congr 1
  refine sum_congr rfl fun c _ => ?_
  ring

/-- B6: the derivative of the OLS score is the same matrix at every beta, so its second
derivative R_T is zero. The score is written as Hmat beta - c, which is its form by
`B6_ols_score_affine`. -/
theorem B6_ols_second_derivative_zero (Hmat : Matrix (Fin p) (Fin p) ℝ) (c : Fin p → ℝ) :
    let s : (Fin p → ℝ) → (Fin p → ℝ) := fun β => Hmat *ᵥ β - c
    (∀ β, fderiv ℝ s β = LinearMap.toContinuousLinearMap (Matrix.toLin' Hmat)) ∧
    (∀ β, fderiv ℝ (fderiv ℝ s) β = 0) := by
  intro s
  have hd : ∀ β, HasFDerivAt s (LinearMap.toContinuousLinearMap (Matrix.toLin' Hmat)) β := by
    intro β
    have := (LinearMap.toContinuousLinearMap (Matrix.toLin' Hmat)).hasFDerivAt (x := β)
    exact this.sub_const c
  have hf : fderiv ℝ s = fun _ => LinearMap.toContinuousLinearMap (Matrix.toLin' Hmat) := by
    ext1 β; exact (hd β).fderiv
  refine ⟨fun β => (hd β).fderiv, fun β => ?_⟩
  rw [hf]
  exact fderiv_const_apply _

/-- B6: with R = 0 (so v = 0) and hess g = 0, (3.8) reduces to b = -grad g . H^{-1} C. -/
theorem B6_ols_bias (A S : Matrix (Fin p) (Fin p) ℝ) (C grad_g : Fin p → ℝ) :
    grad_g ⬝ᵥ (A *ᵥ ((1 / 2 : ℝ) • contract (fun _ _ _ => 0) S - C))
        + (1 / 2) * trace ((0 : Matrix (Fin p) (Fin p) ℝ) * S)
      = -(grad_g ⬝ᵥ (A *ᵥ C)) := by
  have h0 : contract (fun _ _ _ => (0 : ℝ)) S = 0 := by ext a; simp [contract]
  rw [h0, smul_zero, zero_sub, mulVec_neg, dotProduct_neg]
  simp

end Bias
