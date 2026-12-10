import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Bias.BiasFormula

/-!
DB1-DB3 of docs/assumptions_propositions_proofs.md: the bias of the data IRF (items DB1, DB2,
DB3 and eq. (4.4)).

How the objects of the proofs document appear here:
- A circular-block-bootstrap draw is the vector of K block starting points, each in the
  integers mod n (`ZMod n`); under the bootstrap all n^K vectors are equally likely, so E*
  is the average over them. `cbbCount` is the count W_tt.
- In DB2 the bootstrap is an arbitrary probability measure `P`, and only E*[W_tt] = 1 is
  used. `q t` is q_t(betahat_d), `A` is Hhat_d^{-1}, and the vector named beta d is
  betahat_d.
- In the OLS part `X` is the n x p matrix whose rows are the regressors x_t, `w` the vector of
  counts W_tt (so W = `diagonal w`), `y` the responses and `u` the residuals y - X betahat_d.
-/

open MeasureTheory Matrix Finset

namespace Bias

section CircularBlockBootstrap

/-- Circular block bootstrap with n data rows, block length l and K blocks, K l >= n. The
draw is the vector of K starting points on the circle Z/n. Position j (0 <= j < n) of the
resampled series lies in block j / l at offset j % l and holds data row
(start of that block + j % l) mod n. -/
def blockOf (n l K : ℕ) (hl : 0 < l) (hK : n ≤ K * l) (j : Fin n) : Fin K :=
  ⟨j / l, (Nat.div_lt_iff_lt_mul hl).mpr (lt_of_lt_of_le j.isLt hK)⟩

/-- W_tt: the number of positions of the resampled series filled by data row t. -/
def cbbCount (n l K : ℕ) (hl : 0 < l) (hK : n ≤ K * l) (ω : Fin K → ZMod n) (t : ZMod n) : ℕ :=
  #{j : Fin n | ω (blockOf n l K hl hK j) + (((j : ℕ) % l : ℕ) : ZMod n) = t}

/-- DB1: under uniform independent starting points, E*[W_tt] = 1 for every row t. -/
theorem DB1_expected_counts (n l K : ℕ) [NeZero n] (hl : 0 < l) (hK : n ≤ K * l)
    (t : ZMod n) :
    (1 / (Fintype.card (Fin K → ZMod n) : ℝ)) * ∑ ω, (cbbCount n l K hl hK ω t : ℝ) = 1 := by
  -- Swap the sum over draws with the sum over the n positions. Position j holds row t exactly
  -- when the start of its block equals t - (j mod l), and n^(K-1) of the n^K draws do that.
  -- So the total count is n * n^(K-1) = n^K, and the average is 1.
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hKpos : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h | h
    · subst h; simp at hK; omega
    · exact h
  have hcount : ∀ (k : Fin K) (a : ZMod n), #{ω : Fin K → ZMod n | ω k = a} = n ^ (K - 1) := by
    intro k a
    have h := Fintype.card_filter_piFinset_const_eq_of_mem (univ : Finset (ZMod n)) k
      (mem_univ a)
    simpa [Fintype.piFinset_univ, ZMod.card] using h
  have hsum : ∑ ω : Fin K → ZMod n, (cbbCount n l K hl hK ω t : ℝ) = n * n ^ (K - 1) := by
    simp only [cbbCount, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    rw [sum_comm]
    have : ∀ j : Fin n, ∑ ω : Fin K → ZMod n,
        (if ω (blockOf n l K hl hK j) + (((j : ℕ) % l : ℕ) : ZMod n) = t then (1 : ℝ) else 0)
        = (n : ℝ) ^ (K - 1) := by
      intro j
      rw [← Finset.sum_filter, sum_const, nsmul_eq_mul, mul_one]
      have hfilt : (univ.filter fun ω : Fin K → ZMod n =>
          ω (blockOf n l K hl hK j) + (((j : ℕ) % l : ℕ) : ZMod n) = t)
          = univ.filter fun ω : Fin K → ZMod n =>
            ω (blockOf n l K hl hK j) = t - (((j : ℕ) % l : ℕ) : ZMod n) := by
        ext ω; simp [eq_sub_iff_add_eq]
      rw [hfilt, hcount]
      push_cast; ring
    rw [sum_congr rfl fun j _ => this j, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hpow : (n : ℝ) * n ^ (K - 1) = n ^ K := by
    rw [← pow_succ']; congr 1; omega
  rw [hpow]
  push_cast
  field_simp

/-- W_tt for the moving block bootstrap with n = 3 rows, block length l = 2 and K = 2 blocks:
the starting points are in {0, 1} = {0, ..., n - l} and blocks do not wrap. -/
def mbbCount (ω : Fin 2 → Fin 2) (t : ℕ) : ℕ :=
  #{j : Fin 3 | (ω ⟨j / 2, by omega⟩ : ℕ) + j % 2 = t}

/-- DB1, last sentence: E*[W_tt] = 1 fails for the moving block bootstrap. Row 2 can only
appear as the second element of the first block, so summed over the 4 equally likely draws
it is counted 2 times, and E*[W_22] = 2 / 4 = 1/2. Checked by enumeration. -/
theorem DB1_fails_for_moving_block :
    ∑ ω : Fin 2 → Fin 2, mbbCount ω 2 = 2 ∧ Fintype.card (Fin 2 → Fin 2) = 4 := by
  decide

end CircularBlockBootstrap

section ControlVariate

variable {p n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- DB2: L*_b = betahat_d - Hhat_d^{-1} (1/n) sum_t W_tt q_t(betahat_d) has bootstrap mean
betahat_d. Uses only E*[W_tt] = 1 (DB1) and sum_t q_t(betahat_d) = 0 (betahat_d solves the
estimating equation on the same rows). A stands for Hhat_d^{-1}. -/
theorem DB2_control_variate_mean (A : Matrix (Fin p) (Fin p) ℝ) (βd : Fin p → ℝ)
    (q : Fin n → Fin p → ℝ) (hq : ∑ t, q t = 0) (W : Ω → Fin n → ℝ)
    (hWi : ∀ t, Integrable (fun ω => W ω t) P) (hEW : ∀ t, ∫ ω, W ω t ∂P = 1) (i : Fin p) :
    ∫ ω, (βd - A *ᵥ ((1 / (n : ℝ)) • ∑ t, W ω t • q t)) i ∂P = βd i := by
  have hf : ∀ a, Integrable (fun ω => ((1 / (n : ℝ)) • ∑ t, W ω t • q t) a) P := by
    intro a
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    exact (integrable_finsetSum _ fun t _ => (hWi t).mul_const _).const_mul _
  have hAi : Integrable (fun ω => (A *ᵥ ((1 / (n : ℝ)) • ∑ t, W ω t • q t)) i) P := by
    simp only [mulVec, dotProduct]
    exact integrable_finsetSum _ fun a _ => (hf a).const_mul _
  simp only [Pi.sub_apply]
  rw [integral_sub (integrable_const _) hAi, integral_const, integral_mulVec A _ hf]
  have hzero : (fun a => ∫ ω, ((1 / (n : ℝ)) • ∑ t, W ω t • q t) a ∂P) = 0 := by
    ext a
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Pi.zero_apply]
    rw [integral_const_mul, integral_finsetSum _ fun t _ => (hWi t).mul_const _]
    simp only [integral_mul_const, hEW, one_mul]
    have := congrFun hq a
    simp only [Finset.sum_apply, Pi.zero_apply] at this
    rw [this, mul_zero]
  rw [hzero, mulVec_zero]
  simp

/-- DB2, eq. (4.3): for every B >= 1, the control-variate estimator has bootstrap mean
E*[g(beta*)] - g(betahat_d). Each draw b has E*[L*_b] = betahat_d (previous theorem) and
E*[g(beta*_b)] = Eg; nothing is assumed about the dependence between draws. -/
theorem DB2_estimator_mean (B : ℕ) (hB : 0 < B) (G : Fin B → Ω → ℝ) (L : Fin B → Ω → Fin p → ℝ)
    (βd grad_g : Fin p → ℝ) (g_d Eg : ℝ)
    (hGi : ∀ b, Integrable (G b) P) (hLi : ∀ b i, Integrable (fun ω => L b ω i) P)
    (hEG : ∀ b, ∫ ω, G b ω ∂P = Eg) (hEL : ∀ b i, ∫ ω, L b ω i ∂P = βd i) :
    ∫ ω, (1 / (B : ℝ)) * ∑ b, (G b ω - g_d - grad_g ⬝ᵥ (L b ω - βd)) ∂P = Eg - g_d := by
  have hdot : ∀ b, Integrable (fun ω => grad_g ⬝ᵥ (L b ω - βd)) P := by
    intro b
    simp only [dotProduct, Pi.sub_apply]
    exact integrable_finsetSum _ fun i _ => ((hLi b i).sub (integrable_const _)).const_mul _
  have hEdot : ∀ b, ∫ ω, grad_g ⬝ᵥ (L b ω - βd) ∂P = 0 := by
    intro b
    simp only [dotProduct, Pi.sub_apply]
    have hi : ∀ i, Integrable (fun ω => grad_g i * (L b ω i - βd i)) P :=
      fun i => ((hLi b i).sub (integrable_const (βd i))).const_mul (grad_g i)
    rw [integral_finsetSum _ fun i _ => hi i]
    refine sum_eq_zero fun i _ => ?_
    rw [integral_const_mul, integral_sub (hLi b i) (integrable_const _), hEL]
    simp
  have hterm : ∀ b, Integrable (fun ω => G b ω - g_d - grad_g ⬝ᵥ (L b ω - βd)) P :=
    fun b => ((hGi b).sub (integrable_const _)).sub (hdot b)
  rw [integral_const_mul, integral_finsetSum _ fun b _ => hterm b]
  have : ∀ b, ∫ ω, (G b ω - g_d - grad_g ⬝ᵥ (L b ω - βd)) ∂P = Eg - g_d := by
    intro b
    have h1 : Integrable (fun ω => G b ω - g_d) P := (hGi b).sub (integrable_const _)
    rw [integral_sub h1 (hdot b), integral_sub (hGi b) (integrable_const _), hEG, hEdot]
    simp
  rw [sum_congr rfl fun b _ => this b, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hBr : (B : ℝ) ≠ 0 := by exact_mod_cast hB.ne'
  field_simp

end ControlVariate

section OLS

variable {p n : ℕ}

/-- sum_t x_t x_t' = X'X, with x_t the t-th row of X. -/
theorem sum_outer_eq_gram (X : Matrix (Fin n) (Fin p) ℝ) :
    ∑ t, vecMulVec (X t) (X t) = Xᵀ * X := by
  ext a c
  simp [vecMulVec_apply, Matrix.mul_apply]

/-- DB3: q_t(betahat_d) = -x_t u_t with u = y - X betahat_d. -/
theorem DB3_score_at_estimate (X : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (βd : Fin p → ℝ)
    (t : Fin n) :
    (X t ⬝ᵥ βd - y t) • X t = -((y - X *ᵥ βd) t • X t) := by
  ext a
  simp [mulVec, dotProduct]
  ring

/-- DB3: sum_t W_tt q_t(beta) = X'WX beta - X'Wy, so beta*_b solves X'WX beta = X'Wy. -/
theorem DB3_weighted_normal_equations (X : Matrix (Fin n) (Fin p) ℝ) (y w : Fin n → ℝ)
    (β : Fin p → ℝ) :
    ∑ t, w t • ((X t ⬝ᵥ β - y t) • X t)
      = (Xᵀ * diagonal w * X) *ᵥ β - (Xᵀ * diagonal w) *ᵥ y := by
  ext a
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mulVec, dotProduct,
    Matrix.mul_apply, diagonal_apply, transpose_apply, mul_ite, mul_zero, sum_ite_eq',
    mem_univ, ite_true]
  simp only [mul_sub, sub_mul, sum_sub_distrib, sum_mul, mul_sum]
  congr 1
  · rw [sum_comm]
    refine sum_congr rfl fun c _ => sum_congr rfl fun t _ => ?_
    ring
  · refine sum_congr rfl fun t _ => ?_
    ring

/-- DB3: (4.1) in OLS form. With Hhat_d = X'X / n and q_t = -u_t x_t,
L*_b = betahat_d + (X'X)^{-1} X'W u. -/
theorem DB3_control_variate_ols (X : Matrix (Fin n) (Fin p) ℝ) (hn : 0 < n)
    (hG : IsUnit (Xᵀ * X).det) (u w : Fin n → ℝ) (βd : Fin p → ℝ) :
    βd - ((1 / (n : ℝ)) • (Xᵀ * X))⁻¹ *ᵥ ((1 / (n : ℝ)) • ∑ t, w t • (-(u t • X t)))
      = βd + (Xᵀ * X)⁻¹ *ᵥ ((Xᵀ * diagonal w) *ᵥ u) := by
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hinv : ((1 / (n : ℝ)) • (Xᵀ * X))⁻¹ = (n : ℝ) • (Xᵀ * X)⁻¹ := by
    rw [inv_smul_of_ne_zero _ hG _ (one_div_ne_zero hnr), one_div, inv_inv]
  have hsum : ∑ t, w t • (-(u t • X t)) = -((Xᵀ * diagonal w) *ᵥ u) := by
    ext a
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, mulVec, dotProduct,
      Matrix.mul_apply, diagonal_apply, transpose_apply, mul_ite, mul_zero, sum_ite_eq',
      mem_univ, ite_true, ← sum_neg_distrib]
    refine sum_congr rfl fun t _ => ?_
    ring
  rw [hinv, hsum, smul_neg, mulVec_neg, smul_mulVec, mulVec_smul, smul_smul,
    mul_one_div_cancel hnr, one_smul, sub_neg_eq_add]

/-- Eq. (4.4). G = X'X and GW = X'WX invertible, u = y - X betahat_d,
L* = betahat_d + G^{-1} X'W u and beta* = GW^{-1} X'W y. Then
beta* - L* = -(GW / n)^{-1} ((GW - G) / n) (L* - betahat_d), exactly. -/
theorem eq_4_4_vector (X : Matrix (Fin n) (Fin p) ℝ) (hn : 0 < n) (w y : Fin n → ℝ)
    (βd : Fin p → ℝ) (hG : IsUnit (Xᵀ * X).det) (hGW : IsUnit (Xᵀ * diagonal w * X).det) :
    let G := Xᵀ * X
    let GW := Xᵀ * diagonal w * X
    let u := y - X *ᵥ βd
    let L := βd + G⁻¹ *ᵥ ((Xᵀ * diagonal w) *ᵥ u)
    let βstar := GW⁻¹ *ᵥ ((Xᵀ * diagonal w) *ᵥ y)
    βstar - L = -(((1 / (n : ℝ)) • GW)⁻¹ *ᵥ (((1 / (n : ℝ)) • (GW - G)) *ᵥ (L - βd))) := by
  intro G GW u L βstar
  -- With z = X'W u: beta* = betahat_d + GW^{-1} z (substitute y = X betahat_d + u) and
  -- L* - betahat_d = G^{-1} z. The right side is GW^{-1} (GW - G) G^{-1} z after the factors
  -- 1/n cancel, and GW^{-1} (GW - G) G^{-1} = G^{-1} - GW^{-1}.
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hinv : ((1 / (n : ℝ)) • GW)⁻¹ = (n : ℝ) • GW⁻¹ := by
    rw [inv_smul_of_ne_zero _ hGW _ (one_div_ne_zero hnr), one_div, inv_inv]
  set z := (Xᵀ * diagonal w) *ᵥ u with hz
  have hy : y = X *ᵥ βd + u := by simp [u]
  have hβstar : βstar = βd + GW⁻¹ *ᵥ z := by
    simp only [βstar, hz]
    rw [hy, mulVec_add, mulVec_add, mulVec_mulVec, mulVec_mulVec]
    have : GW⁻¹ * (Xᵀ * diagonal w) * X = 1 := by
      rw [Matrix.mul_assoc]; exact nonsing_inv_mul GW hGW
    rw [this, one_mulVec]
  have hL' : L = βd + G⁻¹ *ᵥ z := rfl
  have hL : L - βd = G⁻¹ *ᵥ z := by rw [hL']; abel
  have hM : ((1 / (n : ℝ)) • GW)⁻¹ * ((1 / (n : ℝ)) • (GW - G)) * G⁻¹ = G⁻¹ - GW⁻¹ := by
    rw [hinv, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_one_div_cancel hnr, one_smul,
      Matrix.mul_sub, nonsing_inv_mul GW hGW, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_assoc GW⁻¹ G G⁻¹, mul_nonsing_inv G hG, Matrix.mul_one]
  rw [hL, mulVec_mulVec, mulVec_mulVec, hM, sub_mulVec, hβstar, hL']
  abel

/-- Eq. (4.4) for g(beta) = a . beta + k: the summand of (4.2) equals g(beta*) - g(L*), and
that equals -a . (GW / n)^{-1} ((GW - G) / n) (L* - betahat_d). -/
theorem eq_4_4 (X : Matrix (Fin n) (Fin p) ℝ) (hn : 0 < n) (w y : Fin n → ℝ)
    (βd a : Fin p → ℝ) (k : ℝ) (hG : IsUnit (Xᵀ * X).det)
    (hGW : IsUnit (Xᵀ * diagonal w * X).det) :
    let G := Xᵀ * X
    let GW := Xᵀ * diagonal w * X
    let u := y - X *ᵥ βd
    let L := βd + G⁻¹ *ᵥ ((Xᵀ * diagonal w) *ᵥ u)
    let βstar := GW⁻¹ *ᵥ ((Xᵀ * diagonal w) *ᵥ y)
    let g := fun β : Fin p → ℝ => a ⬝ᵥ β + k
    (g βstar - g βd - a ⬝ᵥ (L - βd) = g βstar - g L) ∧
    (g βstar - g L
      = -(a ⬝ᵥ (((1 / (n : ℝ)) • GW)⁻¹ *ᵥ (((1 / (n : ℝ)) • (GW - G)) *ᵥ (L - βd))))) := by
  intro G GW u L βstar g
  refine ⟨?_, ?_⟩
  · simp only [g, dotProduct_sub]
    ring
  · have h := eq_4_4_vector X hn w y βd hG hGW
    simp only [g]
    rw [← dotProduct_neg, ← h, dotProduct_sub]
    ring

end OLS

end Bias
