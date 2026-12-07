import Bias.Bootstrap
import Bias.Expansion
import Mathlib.Probability.Moments.Variance

/-!
The orders in the variance reduction of DB2 (docs/new_theory_for_validation.md, Section 4).

Everything is indexed by the data length n (n_0 in the note) and lives on the bootstrap
probability space. On R^p with the sup norm:
- `a` is grad g', `Minv n` is (X'W_bX / n)^{-1}, `D n` is (X'W_bX - X'X) / n and `v n` is
  L*_b - betahat_d, as continuous linear maps and vectors. By (4.4), the summand of (4.2) is
  -a (Minv (D v)) for a linear g; `e n` is the extra curvature term of a nonlinear g, zero for
  a linear one.
- The inputs are the orders the note takes from Kuensch (I5): sqrt(n) ||D||,
  sqrt(n) ||L*_b - betahat_d|| and ||Minv|| are O_p(1), and n |e| = O_p(1).

`DB2_summand_orders`: the corrected summand is O_p(n^-1) and the plain summand
g(beta*_b) - g(betahat_d) = a (L*_b - betahat_d) + corrected summand is O_p(n^(-1/2)).

`DB2_variance_ratio`: the ratio of the Monte Carlo variances is O(n^-1), so the ratio of the
standard errors is O(n^(-1/2)). Orders in probability do not bound moments, so this needs
moment conditions: n^2 E*[corrected^2] bounded, and n E*[(a (L*_b - betahat_d))^2] bounded away
from zero, which says the leading term of the plain summand is not degenerate.
-/

open MeasureTheory ProbabilityTheory Filter Topology

namespace Bias

variable {p : ℕ}

local notation "E" => Fin p → ℝ

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- DB2, orders: n |corrected summand| = O_p(1) and sqrt(n) |plain summand| = O_p(1). -/
theorem DB2_summand_orders (a : E →L[ℝ] ℝ) (Minv D : ℕ → Ω → (E →L[ℝ] E)) (v : ℕ → Ω → E)
    (e : ℕ → Ω → ℝ)
    (hM : BoundedInProbability P fun n ω => ‖Minv n ω‖)
    (hD : BoundedInProbability P fun (n : ℕ) ω => Real.sqrt n * ‖D n ω‖)
    (hv : BoundedInProbability P fun (n : ℕ) ω => Real.sqrt n * ‖v n ω‖)
    (he : BoundedInProbability P fun (n : ℕ) ω => (n : ℝ) * |e n ω|) :
    (BoundedInProbability P fun (n : ℕ) ω =>
      (n : ℝ) * |-a (Minv n ω (D n ω (v n ω))) + e n ω|) ∧
    (BoundedInProbability P fun (n : ℕ) ω =>
      Real.sqrt n * |a (v n ω) + (-a (Minv n ω (D n ω (v n ω))) + e n ω)|) := by
  have hn2 : ∀ n : ℕ, (n : ℝ) = Real.sqrt n * Real.sqrt n := fun n =>
    (Real.mul_self_sqrt (Nat.cast_nonneg n)).symm
  -- |a (Minv (D v))| <= ||a|| ||Minv|| ||D|| ||v||.
  have hop : ∀ n ω, |a (Minv n ω (D n ω (v n ω)))|
      ≤ ‖a‖ * ‖Minv n ω‖ * ‖D n ω‖ * ‖v n ω‖ := fun n ω => by
    rw [← Real.norm_eq_abs]
    calc ‖a (Minv n ω (D n ω (v n ω)))‖ ≤ ‖a‖ * ‖Minv n ω (D n ω (v n ω))‖ := a.le_opNorm _
      _ ≤ ‖a‖ * (‖Minv n ω‖ * (‖D n ω‖ * ‖v n ω‖)) := by
          gcongr
          exact ((Minv n ω).le_opNorm _).trans
            (mul_le_mul_of_nonneg_left ((D n ω).le_opNorm _) (norm_nonneg _))
      _ = ‖a‖ * ‖Minv n ω‖ * ‖D n ω‖ * ‖v n ω‖ := by ring
  have hprod : BoundedInProbability P fun (n : ℕ) ω =>
      ‖a‖ * ‖Minv n ω‖ * (Real.sqrt n * ‖D n ω‖) * (Real.sqrt n * ‖v n ω‖) :=
    boundedInProbability_mul (fun n ω => by positivity)
      (boundedInProbability_mul (fun n ω => by positivity)
        (boundedInProbability_mul (fun n ω => norm_nonneg _) (boundedInProbability_const ‖a‖)
          hM) hD) hv
  have hcorr : BoundedInProbability P fun (n : ℕ) ω =>
      (n : ℝ) * |-a (Minv n ω (D n ω (v n ω))) + e n ω| := by
    refine boundedInProbability_mono (fun n ω => ?_) (boundedInProbability_add hprod he)
    have h1 := hop n ω
    calc (n : ℝ) * |-a (Minv n ω (D n ω (v n ω))) + e n ω|
        ≤ (n : ℝ) * (|a (Minv n ω (D n ω (v n ω)))| + |e n ω|) := by
          gcongr
          exact (abs_add_le _ _).trans (by rw [abs_neg])
      _ ≤ (n : ℝ) * (‖a‖ * ‖Minv n ω‖ * ‖D n ω‖ * ‖v n ω‖) + (n : ℝ) * |e n ω| := by
          rw [mul_add]; gcongr
      _ = ‖a‖ * ‖Minv n ω‖ * (Real.sqrt n * ‖D n ω‖) * (Real.sqrt n * ‖v n ω‖)
          + (n : ℝ) * |e n ω| := by
          linear_combination (‖a‖ * ‖Minv n ω‖ * ‖D n ω‖ * ‖v n ω‖) * hn2 n
  refine ⟨hcorr, ?_⟩
  -- sqrt(n) |a v + c| <= ||a|| sqrt(n) ||v|| + n |c|, since sqrt(n) <= n for natural n.
  have hlin : BoundedInProbability P fun (n : ℕ) ω => ‖a‖ * (Real.sqrt n * ‖v n ω‖) :=
    boundedInProbability_mul (fun n ω => by positivity) (boundedInProbability_const ‖a‖) hv
  refine boundedInProbability_mono (fun n ω => ?_) (boundedInProbability_add hlin hcorr)
  have hs : Real.sqrt n ≤ n := by
    rcases sqrt_nat_cases n with h | h
    · rw [h]; exact Nat.cast_nonneg n
    · nlinarith [hn2 n, h]
  have hav : |a (v n ω)| ≤ ‖a‖ * ‖v n ω‖ := by rw [← Real.norm_eq_abs]; exact a.le_opNorm _
  set c := -a (Minv n ω (D n ω (v n ω))) + e n ω
  calc Real.sqrt n * |a (v n ω) + c| ≤ Real.sqrt n * (|a (v n ω)| + |c|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt n * (‖a‖ * ‖v n ω‖) + (n : ℝ) * |c| := by
        rw [mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_left hav (Real.sqrt_nonneg _))
          (mul_le_mul_of_nonneg_right hs (abs_nonneg _))
    _ = ‖a‖ * (Real.sqrt n * ‖v n ω‖) + (n : ℝ) * |c| := by ring

/-- DB2, ratio of the Monte Carlo variances. Write the plain summand as lin + corr, with
lin = a (L*_b - betahat_d), which has bootstrap mean zero (`DB2_control_variate_mean`), and
corr the corrected summand. If n^2 E*[corr^2] <= K and n E*[lin^2] >= c > 0 for every n, then
for all large n, Var*(corr) <= (8 K / c) / n * Var*(lin + corr). -/
theorem DB2_variance_ratio (lin corr : ℕ → Ω → ℝ) (hl : ∀ n, MemLp (lin n) 2 P)
    (hc : ∀ n, MemLp (corr n) 2 P) (hl0 : ∀ n, ∫ ω, lin n ω ∂P = 0) {K c : ℝ} (hcpos : 0 < c)
    (hK : ∀ n : ℕ, (n : ℝ) ^ 2 * ∫ ω, corr n ω ^ 2 ∂P ≤ K)
    (hlow : ∀ n : ℕ, c ≤ (n : ℝ) * ∫ ω, lin n ω ^ 2 ∂P) :
    ∀ᶠ n : ℕ in atTop, ∫ ω, corr n ω ^ 2 ∂P - (∫ ω, corr n ω ∂P) ^ 2
      ≤ (8 * K / c) / n * (∫ ω, (lin n ω + corr n ω) ^ 2 ∂P
        - (∫ ω, (lin n ω + corr n ω) ∂P) ^ 2) := by
  have hK0 : 0 ≤ K := by simpa using hK 0
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop ⌈8 * K / c⌉₊] with n hn1 hnK
  have hN : (0 : ℝ) < n := by exact_mod_cast hn1
  have hNK : 8 * K / c ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hnK)
  have hNK' : 8 * K ≤ c * n := by rw [div_le_iff₀ hcpos] at hNK; linarith
  set a2 := ∫ ω, lin n ω ^ 2 ∂P
  set b2 := ∫ ω, corr n ω ^ 2 ∂P
  set m := ∫ ω, corr n ω ∂P
  have hli := (hl n).integrable_sq
  have hci := (hc n).integrable_sq
  -- m^2 <= b2 (the variance of corr is nonnegative).
  have hm2 : m ^ 2 ≤ b2 := by
    have h := variance_nonneg (corr n) P
    rw [variance_eq_sub (hc n)] at h
    simp only [Pi.pow_apply] at h
    linarith
  -- E (lin + corr)^2 >= a2 / 2 - b2, from (x + y)^2 >= x^2 / 2 - y^2.
  have hplain : a2 / 2 - b2 ≤ ∫ ω, (lin n ω + corr n ω) ^ 2 ∂P := by
    have hsum := ((hl n).add (hc n)).integrable_sq
    have hb : Integrable (fun ω => lin n ω ^ 2 / 2 - corr n ω ^ 2) P := (hli.div_const 2).sub hci
    have h := integral_mono hb hsum fun ω => by
      simp only [Pi.add_apply]
      nlinarith [sq_nonneg (lin n ω + 2 * corr n ω)]
    rw [integral_sub (hli.div_const 2) hci, integral_div] at h
    exact h
  have hmean : ∫ ω, (lin n ω + corr n ω) ∂P = m := by
    rw [integral_add ((hl n).integrable one_le_two) ((hc n).integrable one_le_two), hl0 n,
      zero_add]
  rw [hmean]
  -- b2 <= K / n^2 and a2 >= c / n.
  have hb2 : b2 * n ^ 2 ≤ K := by linarith [hK n]
  have ha2 : c ≤ a2 * n := by linarith [hlow n]
  have hb0 : 0 ≤ b2 := integral_nonneg fun ω => sq_nonneg _
  -- With V = E(lin + corr)^2 - m^2 >= a2 / 2 - 2 b2, the claim follows from
  -- (8 K / c) (a2 / 2 - 2 b2) >= n b2.
  set V := ∫ ω, (lin n ω + corr n ω) ^ 2 ∂P - m ^ 2
  have hV : a2 / 2 - 2 * b2 ≤ V := by simp only [V]; linarith
  have hκ : 0 ≤ 8 * K / c := by positivity
  have hkey : (n : ℝ) * b2 ≤ 8 * K / c * (a2 / 2 - 2 * b2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hcpos]
    -- n b2 c <= 8 K (a2 / 2 - 2 b2): multiply through by n^2 and use b2 n^2 <= K,
    -- a2 n >= c and 8 K <= c n.
    have e0 : (n : ℝ) * c * (b2 * n ^ 2) ≤ (n : ℝ) * c * K :=
      mul_le_mul_of_nonneg_left hb2 (by positivity)
    have e1 : 4 * K * n * c ≤ 4 * K * n * (a2 * n) :=
      mul_le_mul_of_nonneg_left ha2 (by positivity)
    have e2 : 16 * K * (b2 * n ^ 2) ≤ 16 * K * K :=
      mul_le_mul_of_nonneg_left hb2 (by positivity)
    have e3 : K * (8 * K) ≤ K * (c * n) := mul_le_mul_of_nonneg_left hNK' hK0
    have hn2 : (0 : ℝ) < n ^ 2 := by positivity
    refine le_of_mul_le_mul_right ?_ hn2
    nlinarith [e0, e1, e2, e3]
  calc b2 - m ^ 2 ≤ b2 := by nlinarith [sq_nonneg m]
    _ = (n : ℝ)⁻¹ * ((n : ℝ) * b2) := by field_simp
    _ ≤ (n : ℝ)⁻¹ * (8 * K / c * (a2 / 2 - 2 * b2)) :=
        mul_le_mul_of_nonneg_left hkey (by positivity)
    _ ≤ (n : ℝ)⁻¹ * (8 * K / c * V) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hV hκ) (by positivity)
    _ = 8 * K / c / n * V := by field_simp

end Bias
