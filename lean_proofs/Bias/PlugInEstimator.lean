import Mathlib.Topology.Instances.Matrix
import Bias.BiasFormula
import Bias.PlugIn

/-!
The plug-in estimator of (3.10) has the form required by `B8_plugin`:
F(beta, H, R, C, Sigma) = grad g(beta)' H^{-1} (R o Sigma / 2 - C) + tr(hess g(beta) Sigma) / 2
is linear in the moments m = (C, Sigma), F = sum_k phi_k(theta) m_k, and the coefficients
phi_k are continuous at theta_0 = (beta_0, H, R) when H is invertible and grad g, hess g are
continuous at beta_0.

How the objects appear here:
- The parameters theta = (beta, H, R) are one real vector indexed by `ParamIdx p`
  (coordinates of beta, then of H, then of R), so that they live in a single sup-norm space
  and `uniformlyConsistent_pi` applies to (beta-bar, H-hat, R-hat).
- The moments m = (C, Sigma) are one real vector indexed by `MomentIdx p`.
- `grad` and `hess` are the maps beta -> grad g(beta) and beta -> hess g(beta).
- w(theta) = H^{-T} grad g(beta), so that grad g' H^{-1} v = w . v; the coefficient of C_a is
  -w_a and that of Sigma_cd is (1/2) sum_a w_a R_acd + (1/2) hess g_dc.
-/

open Matrix Finset Filter Topology

namespace Bias

variable {p : ℕ}

/-- Index of the parameter vector theta = (beta, H, R). -/
abbrev ParamIdx (p : ℕ) := Fin p ⊕ (Fin p × Fin p) ⊕ (Fin p × Fin p × Fin p)

/-- Index of the moment vector m = (C, Sigma). -/
abbrev MomentIdx (p : ℕ) := Fin p ⊕ (Fin p × Fin p)

def betaOf (θ : ParamIdx p → ℝ) : Fin p → ℝ := fun i => θ (Sum.inl i)

def HOf (θ : ParamIdx p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j => θ (Sum.inr (Sum.inl (i, j)))

def ROf (θ : ParamIdx p → ℝ) : Fin p → Fin p → Fin p → ℝ :=
  fun a c d => θ (Sum.inr (Sum.inr (a, c, d)))

def COf (m : MomentIdx p → ℝ) : Fin p → ℝ := fun a => m (Sum.inl a)

def SigmaOf (m : MomentIdx p → ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun c d => m (Sum.inr (c, d))

/-- The estimator (3.10) as a function of theta and m. -/
noncomputable def Fplug (grad : (Fin p → ℝ) → Fin p → ℝ)
    (hess : (Fin p → ℝ) → Matrix (Fin p) (Fin p) ℝ) (θ : ParamIdx p → ℝ)
    (m : MomentIdx p → ℝ) : ℝ :=
  grad (betaOf θ) ⬝ᵥ ((HOf θ)⁻¹ *ᵥ ((1 / 2 : ℝ) • contract (ROf θ) (SigmaOf m) - COf m))
    + (1 / 2) * trace (hess (betaOf θ) * SigmaOf m)

/-- w(theta) = H^{-T} grad g(beta), as a row vector times H^{-1}. -/
noncomputable def wOf (grad : (Fin p → ℝ) → Fin p → ℝ) (θ : ParamIdx p → ℝ) : Fin p → ℝ :=
  vecMul (grad (betaOf θ)) (HOf θ)⁻¹

/-- The coefficients phi_k(theta) of the moments in (3.10). -/
noncomputable def phiPlug (grad : (Fin p → ℝ) → Fin p → ℝ)
    (hess : (Fin p → ℝ) → Matrix (Fin p) (Fin p) ℝ) (θ : ParamIdx p → ℝ) :
    MomentIdx p → ℝ
  | Sum.inl a => -wOf grad θ a
  | Sum.inr (c, d) => (1 / 2) * ∑ a, wOf grad θ a * ROf θ a c d + (1 / 2) * hess (betaOf θ) d c

/-- (3.10) is linear in the moments: F(theta, m) = sum_k phi_k(theta) m_k. -/
theorem Fplug_linear (grad : (Fin p → ℝ) → Fin p → ℝ)
    (hess : (Fin p → ℝ) → Matrix (Fin p) (Fin p) ℝ) (θ : ParamIdx p → ℝ)
    (m : MomentIdx p → ℝ) :
    Fplug grad hess θ m = ∑ k, phiPlug grad hess θ k * m k := by
  -- grad' H^{-1} v = w . v, and tr(G Sigma) = sum_{c,d} G_dc Sigma_cd; then collect the
  -- coefficients of C_a and of Sigma_cd, exchanging the order of the finite sums.
  set w := wOf grad θ
  set G := hess (betaOf θ)
  set R := ROf θ
  have hdot : grad (betaOf θ) ⬝ᵥ ((HOf θ)⁻¹ *ᵥ ((1 / 2 : ℝ) • contract R (SigmaOf m) - COf m))
      = ∑ a, w a * ((1 / 2) * ∑ c, ∑ d, R a c d * m (Sum.inr (c, d)) - m (Sum.inl a)) := by
    rw [dotProduct_mulVec]
    simp only [dotProduct, w, wOf, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, contract, SigmaOf,
      COf, of_apply]
  have htr : trace (G * SigmaOf m) = ∑ c, ∑ d, G d c * m (Sum.inr (c, d)) := by
    simp only [trace, Matrix.diag, Matrix.mul_apply, SigmaOf, of_apply]
    exact Finset.sum_comm
  have hR : ∑ a, w a * ((1 / 2) * ∑ c, ∑ d, R a c d * m (Sum.inr (c, d)))
      = ∑ c, ∑ d, ((1 / 2) * ∑ a, w a * R a c d) * m (Sum.inr (c, d)) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun a _ => ?_
    ring
  rw [Fplug, hdot, htr, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [phiPlug, mul_sub, Finset.sum_sub_distrib, hR, add_mul, Finset.sum_add_distrib]
  simp only [neg_mul, Finset.sum_neg_distrib, Finset.mul_sum]
  simp only [w, R, G]
  ring

/-- The coefficients phi_k are continuous at theta_0 when H(theta_0) is invertible and grad g,
hess g are continuous at beta_0. With `Fplug_linear` this is the hypothesis on phi of
`B8_plugin`. -/
theorem phiPlug_continuousAt (grad : (Fin p → ℝ) → Fin p → ℝ)
    (hess : (Fin p → ℝ) → Matrix (Fin p) (Fin p) ℝ) (θ0 : ParamIdx p → ℝ)
    (hdet : (HOf θ0).det ≠ 0) (hg : ContinuousAt grad (betaOf θ0))
    (hh : ContinuousAt hess (betaOf θ0)) : ContinuousAt (phiPlug grad hess) θ0 := by
  have hβ : Continuous (betaOf (p := p)) := continuous_pi fun i => continuous_apply _
  have hH : Continuous (HOf (p := p)) :=
    continuous_pi fun i => continuous_pi fun j => continuous_apply _
  have hRc : ∀ a c d, Continuous fun θ : ParamIdx p → ℝ => ROf θ a c d :=
    fun a c d => continuous_apply _
  have hentry : ∀ i j, Continuous fun A : Matrix (Fin p) (Fin p) ℝ => A i j :=
    fun i j => (continuous_apply j).comp (continuous_apply i)
  -- H -> H^{-1} is continuous at an invertible matrix.
  have hinv : ContinuousAt (fun θ => (HOf θ)⁻¹) θ0 := by
    refine (continuousAt_matrix_inv (HOf θ0) ?_).comp hH.continuousAt
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hdet
  have hgr : ContinuousAt (fun θ => grad (betaOf θ)) θ0 := hg.comp hβ.continuousAt
  have hw : ∀ a, ContinuousAt (fun θ => wOf grad θ a) θ0 := fun a => by
    simp only [wOf, vecMul, dotProduct]
    refine tendsto_finsetSum _ fun i _ => ?_
    exact ((continuous_apply i).continuousAt.comp hgr).mul
      ((hentry i a).continuousAt.comp hinv)
  have hG : ∀ c d, ContinuousAt (fun θ => hess (betaOf θ) d c) θ0 := fun c d =>
    (hentry d c).continuousAt.comp (hh.comp hβ.continuousAt)
  refine continuousAt_pi.2 fun k => ?_
  rcases k with a | ⟨c, d⟩
  · exact (hw a).neg
  · exact (continuousAt_const.mul (tendsto_finsetSum _ fun a _ =>
      (hw a).mul (hRc a c d).continuousAt)).add (continuousAt_const.mul (hG c d))

end Bias
