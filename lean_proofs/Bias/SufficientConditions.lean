import Bias.ExactCovariance
import Bias.PlugIn

/-!
The steps of Section 7.3 of docs/bias_expansion_requirements.md that lead from sufficient
conditions to property (P1) and to the rate used by Proposition A.1(a), from (P1) and (P4) to
the convergence of R_T(betahat), and from (P3a), (P3b) and (P4) to hypotheses 2 and 3 of B8'
(Proposition C.1).

How the objects appear here, on R^p with the sup norm:
- `Rfun T omega beta` is R_T(beta) as a bilinear map, `R` its limit; the entry (a, c, d) of a
  bilinear map B is B(e_c, e_d)_a, with e_c = `Pi.single c 1`.
- The rate R_T(beta_0) - R = O_p(T^(-1/2)) follows from the entries of
  R_T(beta_0) = T^-1 sum_{t<T} nabla^2 q_t(beta_0) having summable covariances, by Chebyshev's
  inequality (`P1_of_summable_autocovariances`), and implies (P1), R_T(beta_0) -> R in
  probability (`P1_of_rate`). The covariance condition is |Cov(X_s, X_t)| <= gamma(|s - t|)
  with sum_k gamma(k) <= Gamma, which is summability of the autocovariances when the process
  is stationary and does not require stationarity.
- (P4) is uniform integrability of R_T(betahat). With Assumption C, consistency of betahat and
  (P1) it gives R_T(betahat) -> R in probability (`P4_tendsto_of_P1`).
- Hypothesis 2 of B8' asks E|V_{T,m} - v_0| <= e_T -> 0 for each coordinate V of
  (betahat, H_T(betahat), R_T(betahat)). Since every reference run has the distribution of
  the single run, it is E|V_T - v_0| -> 0 for one run: from (P3a) for betahat (`hyp2_beta`),
  from (P3b) for H_T(betahat) (`hyp2_H`), and from (P4) with the convergence above by Vitali's
  theorem for R_T(betahat) (`hyp2_R`). `hyp2_sample_mean` passes it to
  `sample_mean_uniformlyToZero`.
- Hypothesis 3 of B8' needs bounded second moments of the coordinates of
  sqrt(T) (betahat - beta_0); they follow from (P3a) (`second_moment_of_P3a`), so (P5) does not
  list them. `sample_cov_rootM_Chat` and `sample_cov_rootM_Sigmahat` give the rate sqrt(M) of
  the two sample covariances under (P3a) and (P5).
-/

open MeasureTheory Filter Topology

namespace Bias

variable {p : ℕ}

local notation "E" => Fin p → ℝ

/-- The lag |s - t| between two time indices. -/
def lag (s t : ℕ) : ℕ := s - t + (t - s)

/-- Each lag k = |s - t| occurs at most twice for a fixed s:
sum_{t<T} gamma(|s - t|) <= 2 sum_{k<T} gamma(k) for s < T and gamma >= 0. -/
theorem sum_lag_le (γ : ℕ → ℝ) (hγ : ∀ k, 0 ≤ γ k) (T s : ℕ) (hs : s < T) :
    ∑ t ∈ Finset.range T, γ (lag s t) ≤ 2 * ∑ k ∈ Finset.range T, γ k := by
  rw [← Finset.sum_range_add_sum_Ico _ (show s + 1 ≤ T by omega)]
  -- t <= s: the lags s - t run over 0, ..., s.
  have h1 : ∑ t ∈ Finset.range (s + 1), γ (lag s t) = ∑ k ∈ Finset.range (s + 1), γ k := by
    rw [← Finset.sum_range_reflect (fun k => γ k) (s + 1)]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [Finset.mem_range] at ht
    congr 1; unfold lag; omega
  -- t > s: the lags t - s run over 1, ..., T - s - 1.
  have h2 : ∑ t ∈ Finset.Ico (s + 1) T, γ (lag s t)
      = ∑ k ∈ Finset.range (T - (s + 1)), γ (k + 1) := by
    rw [Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1; unfold lag; omega
  have hsub : ∀ n, n ≤ T → ∑ k ∈ Finset.range n, γ k ≤ ∑ k ∈ Finset.range T, γ k := fun n hn =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn) fun k _ _ => hγ k
  have h3 := Finset.sum_range_succ' (fun k => γ k) (T - (s + 1))
  have h4 := hsub (T - (s + 1) + 1) (by omega)
  have h5 := hsub (s + 1) (by omega)
  rw [h1, h2]
  linarith [hγ 0]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Chebyshev's inequality for a sample mean with summable covariances: if
|E[(X_s - mu)(X_t - mu)]| <= gamma(|s - t|) with gamma >= 0 and sum_k gamma(k) <= Gamma, then
E(sum_{t<T} (X_t - mu))^2 <= 2 Gamma T, so sqrt(T) |T^-1 sum_{t<T} X_t - mu| = O_p(1). With
mu = E X_t these are the autocovariances. -/
theorem mean_rootT_bounded_of_autocov (X : ℕ → Ω → ℝ) (μ : ℝ) (hX : ∀ t, MemLp (X t) 2 P)
    (γ : ℕ → ℝ) {Γ : ℝ} (hγ0 : ∀ k, 0 ≤ γ k) (hΓ : ∀ n, ∑ k ∈ Finset.range n, γ k ≤ Γ)
    (hcov : ∀ s t, |∫ ω, (X s ω - μ) * (X t ω - μ) ∂P| ≤ γ (lag s t)) :
    BoundedInProbability P fun (T : ℕ) ω =>
      Real.sqrt T * |(T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, X t ω - μ| := by
  set S : ℕ → Ω → ℝ := fun T ω => ∑ t ∈ Finset.range T, (X t ω - μ)
  have hΓ0 : 0 ≤ Γ := by simpa using hΓ 0
  -- (sqrt(T) |mean - mu|)^2 = S_T^2 / T.
  have hY2 : ∀ (T : ℕ) ω, (Real.sqrt T * |(T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, X t ω - μ|) ^ 2
      = S T ω ^ 2 / T := by
    intro T ω
    rcases Nat.eq_zero_or_pos T with h | h
    · subst h; simp [S]
    · have hT : (T : ℝ) ≠ 0 := by positivity
      have hS : (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, X t ω - μ = (T : ℝ)⁻¹ * S T ω := by
        simp only [S, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp
      rw [mul_pow, sq_abs, Real.sq_sqrt (Nat.cast_nonneg _), hS]
      field_simp
  have hL2 : ∀ t, MemLp (fun ω => X t ω - μ) 2 P := fun t => (hX t).sub (memLp_const μ)
  have hprod : ∀ s t, Integrable (fun ω => (X s ω - μ) * (X t ω - μ)) P :=
    fun s t => (hL2 s).integrable_mul (hL2 t)
  have hexp : ∀ T ω, S T ω ^ 2
      = ∑ s ∈ Finset.range T, ∑ t ∈ Finset.range T, (X s ω - μ) * (X t ω - μ) := by
    intro T ω; rw [sq, Finset.sum_mul_sum]
  have hint : ∀ T, Integrable (fun ω => S T ω ^ 2) P := fun T =>
    (integrable_finsetSum _ fun s _ => integrable_finsetSum _ fun t _ => hprod s t).congr
      (Eventually.of_forall fun ω => (hexp T ω).symm)
  -- E S_T^2 = sum_s sum_t Cov(X_s, X_t) <= sum_s 2 Gamma = 2 Gamma T.
  have hES : ∀ T : ℕ, ∫ ω, S T ω ^ 2 ∂P ≤ T * (2 * Γ) := by
    intro T
    rw [integral_congr_ae (Eventually.of_forall (hexp T)),
      integral_finsetSum _ fun s _ => integrable_finsetSum _ fun t _ => hprod s t]
    calc ∑ s ∈ Finset.range T, ∫ ω, ∑ t ∈ Finset.range T, (X s ω - μ) * (X t ω - μ) ∂P
        = ∑ s ∈ Finset.range T, ∑ t ∈ Finset.range T, ∫ ω, (X s ω - μ) * (X t ω - μ) ∂P :=
          Finset.sum_congr rfl fun s _ => integral_finsetSum _ fun t _ => hprod s t
      _ ≤ ∑ s ∈ Finset.range T, ∑ t ∈ Finset.range T, γ (lag s t) :=
          Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun t _ =>
            (le_abs_self _).trans (hcov s t)
      _ ≤ ∑ s ∈ Finset.range T, 2 * Γ := Finset.sum_le_sum fun s hs =>
          (sum_lag_le γ hγ0 T s (Finset.mem_range.1 hs)).trans (by linarith [hΓ T])
      _ = T * (2 * Γ) := by simp
  -- Markov with q = 2.
  refine boundedInProbability_of_moment _ (fun T ω => by positivity) (q := 2) (C := 2 * Γ)
    two_pos (fun T => ?_) fun T => ?_
  · refine ((hint T).div_const (T : ℝ)).congr (Eventually.of_forall fun ω => ?_)
    simp only [Real.rpow_two]
    exact (hY2 T ω).symm
  · have hfun : (fun ω => (Real.sqrt T * |(T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, X t ω - μ|) ^ (2 : ℝ))
        = fun ω => S T ω ^ 2 / T := by
      ext ω; rw [Real.rpow_two, hY2]
    rw [hfun, integral_div]
    rcases Nat.eq_zero_or_pos T with h | h
    · subst h; simp; linarith
    · rw [div_le_iff₀ (by positivity)]
      linarith [hES T]

/-- A finite sum of O_p(1) sequences is O_p(1). -/
theorem boundedInProbability_finset_sum {ι : Type*} (s : Finset ι) {X : ι → ℕ → Ω → ℝ}
    (h : ∀ i ∈ s, BoundedInProbability P (X i)) :
    BoundedInProbability P fun T ω => ∑ i ∈ s, X i T ω := by
  classical
  induction s using Finset.induction_on with
  | empty => exact boundedInProbability_const_le 0 fun T ω => by simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact boundedInProbability_add (h i (Finset.mem_insert_self i s))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- The operator norm of a bilinear map on R^p with the sup norm is at most the sum of the
absolute values of its entries B(e_c, e_d)_a. -/
theorem opNorm_le_sum_entries (B : E →L[ℝ] E →L[ℝ] E) :
    ‖B‖ ≤ ∑ a, ∑ c, ∑ d, |B (Pi.single c 1) (Pi.single d 1) a| := by
  have hbasis : ∀ z : E, z = ∑ c, z c • (Pi.single c 1 : E) := fun z => by
    ext i; simp [Pi.single_apply]
  refine ContinuousLinearMap.opNorm_le_bound₂ B (by positivity) fun x y => ?_
  have hcoord : ∀ a, B x y a = ∑ c, ∑ d, x c * y d * B (Pi.single c 1) (Pi.single d 1) a := by
    intro a
    conv_lhs => rw [hbasis x, hbasis y]
    simp only [map_sum, map_smul, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    simp only [Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    ring
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => ?_
  rw [Real.norm_eq_abs, hcoord a]
  calc |∑ c, ∑ d, x c * y d * B (Pi.single c 1) (Pi.single d 1) a|
      ≤ ∑ c, ∑ d, |x c * y d * B (Pi.single c 1) (Pi.single d 1) a| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun c _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ c, ∑ d, ‖x‖ * ‖y‖ * |B (Pi.single c 1) (Pi.single d 1) a| := by
        refine Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun d _ => ?_
        rw [abs_mul, abs_mul]
        gcongr
        · exact abs_coord_le x c
        · exact abs_coord_le y d
    _ = ‖x‖ * ‖y‖ * ∑ c, ∑ d, |B (Pi.single c 1) (Pi.single d 1) a| := by
        rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]
    _ ≤ (∑ a, ∑ c, ∑ d, |B (Pi.single c 1) (Pi.single d 1) a|) * ‖x‖ * ‖y‖ := by
        have hs : ∑ c, ∑ d, |B (Pi.single c 1) (Pi.single d 1) a|
            ≤ ∑ a', ∑ c, ∑ d, |B (Pi.single c 1) (Pi.single d 1) a'| :=
          Finset.single_le_sum (f := fun a' => ∑ c, ∑ d, |B (Pi.single c 1) (Pi.single d 1) a'|)
            (fun _ _ => by positivity) (Finset.mem_univ a)
        have hxy : 0 ≤ ‖x‖ * ‖y‖ := by positivity
        nlinarith

/-- The rate R_T(beta_0) - R = O_p(T^(-1/2)) from its sufficient condition. If each entry of
R_T(beta_0) is the sample mean T^-1 sum_{t<T} X_t of entries X_t = nabla^2 q_t(beta_0)_acd,
and these have covariances around the entry of R bounded by gamma_acd(|s - t|) with
sum_k gamma_acd(k) <= Gamma, then sqrt(T) ||R_T(beta_0) - R|| = O_p(1). This rate is the
hypothesis of Proposition A.1(a), and it implies (P1) (`P1_of_rate`). -/
theorem P1_of_summable_autocovariances (Rfun : ℕ → Ω → E → (E →L[ℝ] E →L[ℝ] E))
    (R : E →L[ℝ] E →L[ℝ] E) (β0 : E) (X : Fin p → Fin p → Fin p → ℕ → Ω → ℝ)
    (hrep : ∀ (T : ℕ) ω a c d, Rfun T ω β0 (Pi.single c 1) (Pi.single d 1) a
      = (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, X a c d t ω)
    (hX : ∀ a c d t, MemLp (X a c d t) 2 P) (γ : Fin p → Fin p → Fin p → ℕ → ℝ) {Γ : ℝ}
    (hγ0 : ∀ a c d k, 0 ≤ γ a c d k) (hΓ : ∀ a c d n, ∑ k ∈ Finset.range n, γ a c d k ≤ Γ)
    (hcov : ∀ a c d s t, |∫ ω, (X a c d s ω - R (Pi.single c 1) (Pi.single d 1) a)
      * (X a c d t ω - R (Pi.single c 1) (Pi.single d 1) a) ∂P| ≤ γ a c d (lag s t)) :
    BoundedInProbability P fun (T : ℕ) ω => Real.sqrt T * ‖Rfun T ω β0 - R‖ := by
  have hentry : ∀ a c d, BoundedInProbability P fun (T : ℕ) ω => Real.sqrt T *
      |(T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, X a c d t ω - R (Pi.single c 1) (Pi.single d 1) a| :=
    fun a c d => mean_rootT_bounded_of_autocov (X a c d) _ (hX a c d) (γ a c d) (hγ0 a c d)
      (hΓ a c d) (hcov a c d)
  refine boundedInProbability_mono (fun T ω => ?_)
    (boundedInProbability_finset_sum Finset.univ fun a _ =>
      boundedInProbability_finset_sum Finset.univ fun c _ =>
        boundedInProbability_finset_sum Finset.univ fun d _ => hentry a c d)
  refine (mul_le_mul_of_nonneg_left (opNorm_le_sum_entries _) (Real.sqrt_nonneg _)).trans
    (le_of_eq ?_)
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ =>
    Finset.sum_congr rfl fun d _ => ?_
  rw [show (Rfun T ω β0 - R) (Pi.single c 1) (Pi.single d 1) a
      = Rfun T ω β0 (Pi.single c 1) (Pi.single d 1) a - R (Pi.single c 1) (Pi.single d 1) a
      from rfl, hrep T ω a c d, Finset.mul_sum]

/-- (P1), R_T(beta_0) -> R in probability, from the rate sqrt(T) ||R_T(beta_0) - R|| = O_p(1)
that `P1_of_summable_autocovariances` gives and Proposition A.1(a) uses. -/
theorem P1_of_rate (Rfun : ℕ → Ω → E → (E →L[ℝ] E →L[ℝ] E)) (R : E →L[ℝ] E →L[ℝ] E) (β0 : E)
    (hrate : BoundedInProbability P fun (T : ℕ) ω => Real.sqrt T * ‖Rfun T ω β0 - R‖) :
    TendstoInMeasure P (fun T ω => ‖Rfun T ω β0 - R‖) atTop 0 :=
  tendstoInMeasure_of_rootT_bounded (fun T ω => by positivity) hrate

/-- R_T(betahat) -> R in probability, the convergence that (P4) gives together with
Assumption C, consistency and (P1). With Assumption C on the ball of radius rho around beta_0
(||R_T(beta) - R_T(beta_0)|| <= Mbar_T ||beta - beta_0||, Mbar_T = O_p(1)), betahat consistent
and (P1), R_T(beta_0) -> R in probability, R_T(betahat) -> R in probability. -/
theorem P4_tendsto_of_P1 (Rfun : ℕ → Ω → E → (E →L[ℝ] E →L[ℝ] E)) (R : E →L[ℝ] E →L[ℝ] E) (β0 : E)
    {ρ : ℝ} (hρ : 0 < ρ) (Mbar : ℕ → Ω → ℝ) (hM0 : ∀ T ω, 0 ≤ Mbar T ω)
    (hMbound : BoundedInProbability P Mbar)
    (hlip : ∀ T ω, ∀ β ∈ Metric.ball β0 ρ,
      ‖Rfun T ω β - Rfun T ω β0‖ ≤ Mbar T ω * ‖β - β0‖)
    (βhat : ℕ → Ω → E) (hcons : TendstoInMeasure P βhat atTop fun _ => β0)
    (hP1 : TendstoInMeasure P (fun T ω => ‖Rfun T ω β0 - R‖) atTop 0) :
    TendstoInMeasure P (fun T ω => ‖Rfun T ω (βhat T ω) - R‖) atTop 0 := by
  -- ||betahat - beta_0|| -> 0 in probability.
  have hd : TendstoInMeasure P (fun T ω => ‖βhat T ω - β0‖) atTop 0 := by
    rw [tendstoInMeasure_iff_measureReal_norm] at hcons ⊢
    intro ε hε
    refine (hcons ε hε).congr fun T => ?_
    congr 1; ext ω
    simp only [Pi.zero_apply, sub_zero, Set.mem_ofPred_eq, norm_norm]
  -- Mbar ||betahat - beta_0|| + ||R_T(beta_0) - R|| -> 0.
  have hsum := tendstoInMeasure_add (tendstoInMeasure_mul_bounded hd
    (boundedInProbability_mono (fun T ω => le_of_eq (abs_of_nonneg (hM0 T ω))) hMbound)) hP1
  have hout : Tendsto (fun T => P.real {ω | ρ ≤ ‖βhat T ω - β0‖}) atTop (𝓝 0) := by
    rw [tendstoInMeasure_iff_measureReal_norm] at hd
    refine (hd ρ hρ).congr fun T => ?_
    congr 1; ext ω
    simp only [Pi.zero_apply, sub_zero, Set.mem_ofPred_eq, norm_norm]
  refine tendstoInMeasure_of_le_off (fun T => {ω | ρ ≤ ‖βhat T ω - β0‖}) hout
    (fun T ω => by positivity) (fun T ω hω => ?_) hsum
  simp only [Set.mem_ofPred_eq, not_le] at hω
  have hball : βhat T ω ∈ Metric.ball β0 ρ := by rwa [Metric.mem_ball, dist_eq_norm]
  calc ‖Rfun T ω (βhat T ω) - R‖
      = ‖(Rfun T ω (βhat T ω) - Rfun T ω β0) + (Rfun T ω β0 - R)‖ := by congr 1; abel
    _ ≤ ‖Rfun T ω (βhat T ω) - Rfun T ω β0‖ + ‖Rfun T ω β0 - R‖ :=
        norm_add_le (Rfun T ω (βhat T ω) - Rfun T ω β0) (Rfun T ω β0 - R)
    _ ≤ ‖βhat T ω - β0‖ * Mbar T ω + ‖Rfun T ω β0 - R‖ := by
        rw [mul_comm]; gcongr; exact hlip T ω _ hball

omit [IsProbabilityMeasure P] in
/-- If E[sqrt(T) |W_T|] <= C for every T, then E|W_T| -> 0. -/
theorem integral_abs_tendsto_zero_of_scaled {W : ℕ → Ω → ℝ} {C : ℝ}
    (hC : ∀ T : ℕ, ∫ ω, Real.sqrt T * |W T ω| ∂P ≤ C) :
    Tendsto (fun T => ∫ ω, |W T ω| ∂P) atTop (𝓝 0) := by
  have hlim : Tendsto (fun T : ℕ => C / Real.sqrt T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_sqrt_nat
  refine squeeze_zero' (Eventually.of_forall fun T => integral_nonneg fun ω => abs_nonneg _)
    ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with T hT
  have hs : 0 < Real.sqrt T := Real.sqrt_pos.mpr (by exact_mod_cast hT)
  rw [le_div_iff₀ hs, mul_comm, ← integral_const_mul]
  exact hC T

/-- Hypothesis 2 of B8' for the coordinates of betahat, from (P3a): if T ||betahat - beta_0||^2
is uniformly integrable, written with x_T = betahat_T - beta_0, then E|x_{T,c}| -> 0. -/
theorem hyp2_beta (x : ℕ → Ω → E)
    (hui : UniformlyIntegrable P fun (T : ℕ) ω => (Real.sqrt T * ‖x T ω‖) ^ 2) (c : Fin p) :
    Tendsto (fun T => ∫ ω, |x T ω c| ∂P) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := hui.integral_abs_le
  -- sqrt(T) |x_c| <= sqrt(T) ||x|| <= 1 + (sqrt(T) ||x||)^2.
  have hpt : ∀ (T : ℕ) ω, Real.sqrt T * |x T ω c| ≤ 1 + (Real.sqrt T * ‖x T ω‖) ^ 2 :=
    fun T ω => by
      have h2 : Real.sqrt T * |x T ω c| ≤ Real.sqrt T * ‖x T ω‖ :=
        mul_le_mul_of_nonneg_left (abs_coord_le _ c) (Real.sqrt_nonneg _)
      nlinarith [sq_nonneg (Real.sqrt T * ‖x T ω‖ - 1)]
  have hdom : ∀ T : ℕ, Integrable (fun ω => 1 + (Real.sqrt T * ‖x T ω‖) ^ 2) P :=
    fun T => (integrable_const 1).add (hui.1 T)
  refine integral_abs_tendsto_zero_of_scaled (C := 1 + C) fun T => ?_
  · have hb := integral_mono_of_nonneg (Eventually.of_forall fun ω => by positivity) (hdom T)
      (Eventually.of_forall (hpt T))
    rw [integral_add (integrable_const 1) (hui.1 T)] at hb
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul] at hb
    have hCT : ∫ ω, (Real.sqrt T * ‖x T ω‖) ^ 2 ∂P ≤ C :=
      le_trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun ω =>
        (abs_of_nonneg (sq_nonneg _)).symm))) (hC T)
    linarith

omit [IsProbabilityMeasure P] in
/-- Hypothesis 2 of B8' for the entries of H_T(betahat), from (P3b): if
sup_T E(sqrt(T) ||H_T(betahat) - H||) <= C, written with A_T = H_T(betahat) - H, then
E|A_{T,ac}| -> 0. -/
theorem hyp2_H (A : ℕ → Ω → (E →L[ℝ] E)) {C : ℝ}
    (hmomA : ∀ T : ℕ, Integrable (fun ω => Real.sqrt T * ‖A T ω‖) P ∧
      ∫ ω, Real.sqrt T * ‖A T ω‖ ∂P ≤ C) (a c : Fin p) :
    Tendsto (fun T => ∫ ω, |A T ω (Pi.single c 1) a| ∂P) atTop (𝓝 0) := by
  -- |A_ac| <= ||A e_c|| <= ||A||, since ||e_c|| = 1.
  have hpt : ∀ T ω, |A T ω (Pi.single c 1) a| ≤ ‖A T ω‖ := fun T ω => by
    refine (abs_coord_le _ a).trans (((A T ω).le_opNorm _).trans (le_of_eq ?_))
    rw [show ‖(Pi.single c 1 : E)‖ = 1 by simp [Pi.norm_single], mul_one]
  refine integral_abs_tendsto_zero_of_scaled (C := C) fun T =>
    (integral_mono_of_nonneg (Eventually.of_forall fun ω => by positivity) (hmomA T).1
      (Eventually.of_forall fun ω => mul_le_mul_of_nonneg_left (hpt T ω)
        (Real.sqrt_nonneg _))).trans (hmomA T).2

/-- Hypothesis 2 of B8' for the entries of R_T(betahat), from (P4) by Vitali's theorem: if
||R_T(betahat) - R|| -> 0 in probability (`P4_tendsto_of_P1`) and the entry R_T(betahat)_acd
is uniformly integrable over T (P4), then E|R_T(betahat)_acd - R_acd| -> 0. -/
theorem hyp2_R (Rb : ℕ → Ω → (E →L[ℝ] E →L[ℝ] E)) (R : E →L[ℝ] E →L[ℝ] E) (a c d : Fin p)
    (hmeas : ∀ T, Measurable fun ω => Rb T ω (Pi.single c 1) (Pi.single d 1) a)
    (hconv : TendstoInMeasure P (fun T ω => ‖Rb T ω - R‖) atTop 0)
    (hui : UniformlyIntegrable P fun T ω => Rb T ω (Pi.single c 1) (Pi.single d 1) a) :
    Tendsto (fun T => ∫ ω, |Rb T ω (Pi.single c 1) (Pi.single d 1) a
      - R (Pi.single c 1) (Pi.single d 1) a| ∂P) atTop (𝓝 0) := by
  set W : ℕ → Ω → ℝ := fun T ω => |Rb T ω (Pi.single c 1) (Pi.single d 1) a
    - R (Pi.single c 1) (Pi.single d 1) a|
  -- |entry| <= ||e_c|| ||e_d|| ||Rb - R|| = ||Rb - R||.
  have hpt : ∀ T ω, W T ω ≤ ‖Rb T ω - R‖ := fun T ω => by
    refine (abs_coord_le ((Rb T ω - R) (Pi.single c 1) (Pi.single d 1)) a).trans (((Rb T ω - R).le_opNorm₂ _ _).trans (le_of_eq ?_))
    rw [show ‖(Pi.single c 1 : E)‖ = 1 by simp [Pi.norm_single],
      show ‖(Pi.single d 1 : E)‖ = 1 by simp [Pi.norm_single], mul_one, mul_one]
  have hW0 : ∀ T ω, 0 ≤ W T ω := fun T ω => abs_nonneg _
  have hWconv : TendstoInMeasure P W atTop 0 :=
    tendstoInMeasure_of_le_off (fun _ => ∅) (by simp) hW0 (fun T ω _ => hpt T ω) hconv
  have hWui : UniformlyIntegrable P W :=
    (uniformlyIntegrable_sub hui (uniformlyIntegrable_const _)).abs
  exact tendsto_integral_of_uniformlyIntegrable
    (fun T => continuous_abs.measurable.comp ((hmeas T).sub_const _)) hWui
    hWconv

/-- Hypothesis 2 of B8' for the sample means over the reference runs: if run m at length T has
E|V_{T,m} - v_0| equal to E|V_T - v_0| for a single run V_T (the runs share its distribution)
and E|V_T - v_0| -> 0, which the three theorems above give, then the sample mean converges to
v_0 in probability uniformly in M. -/
theorem hyp2_sample_mean (V : ℕ → ℕ → Ω → ℝ) (Z : ℕ → Ω → ℝ) (v0 : ℝ)
    (hint : ∀ T m, Integrable (V T m) P)
    (hsame : ∀ T m, ∫ ω, |V T m ω - v0| ∂P = ∫ ω, |Z T ω - v0| ∂P)
    (hZ : Tendsto (fun T => ∫ ω, |Z T ω - v0| ∂P) atTop (𝓝 0)) :
    UniformlyToZero P fun T M ω => (1 / (M : ℝ)) * ∑ m ∈ Finset.range M, V T m ω - v0 :=
  sample_mean_uniformlyToZero V v0 _ hZ hint fun T m => (hsame T m).le

/-- The bounded second moments of sqrt(T) (betahat - beta_0) that hypothesis 3 of B8' uses,
from (P3a). Write x_{T,m} = betahat_{T,m} - beta_0 for reference run m, with
E(sqrt(T) ||x_{T,m}||)^2 equal to E(sqrt(T) ||z_T||)^2 for a single run z_T (the runs share its
distribution). If (sqrt(T) ||z_T||)^2 is uniformly integrable, then the variance of every
coordinate sqrt(T) x_{T,m,c} is at most one constant K for every T and m, since the variance
is at most the second moment and |x_c| <= ||x||. -/
theorem second_moment_of_P3a (x : ℕ → ℕ → Ω → E) (z : ℕ → Ω → E) (c : Fin p) (μ : ℕ → ℝ)
    (hx : ∀ (T : ℕ) m, Measurable (x T m))
    (hint : ∀ (T : ℕ) m, Integrable (fun ω => (Real.sqrt T * ‖x T m ω‖) ^ 2) P)
    (hsame : ∀ (T : ℕ) m, ∫ ω, (Real.sqrt T * ‖x T m ω‖) ^ 2 ∂P
      = ∫ ω, (Real.sqrt T * ‖z T ω‖) ^ 2 ∂P)
    (hui : UniformlyIntegrable P fun (T : ℕ) ω => (Real.sqrt T * ‖z T ω‖) ^ 2)
    (hμ : ∀ (T : ℕ) m, ∫ ω, Real.sqrt T * x T m ω c ∂P = μ T) :
    ∃ K, ∀ (T : ℕ) m, Integrable (fun ω => (Real.sqrt T * x T m ω c - μ T) ^ 2) P ∧
      ∫ ω, (Real.sqrt T * x T m ω c - μ T) ^ 2 ∂P ≤ K := by
  obtain ⟨C, hC⟩ := hui.integral_abs_le
  refine ⟨C, fun T m => ?_⟩
  have hYmeas : Measurable fun ω => Real.sqrt T * x T m ω c :=
    measurable_const.mul ((measurable_pi_apply c).comp (hx T m))
  -- (sqrt(T) x_c)^2 <= (sqrt(T) ||x||)^2.
  have hle : ∀ ω, (Real.sqrt T * x T m ω c) ^ 2 ≤ (Real.sqrt T * ‖x T m ω‖) ^ 2 := fun ω => by
    have h1 : |Real.sqrt T * x T m ω c| ≤ Real.sqrt T * ‖x T m ω‖ := by
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_left (abs_coord_le _ c) (Real.sqrt_nonneg _)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hY2 : Integrable (fun ω => (Real.sqrt T * x T m ω c) ^ 2) P :=
    (hint T m).mono' (hYmeas.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hle ω)
  have hY : Integrable (fun ω => Real.sqrt T * x T m ω c) P :=
    ((memLp_two_iff_integrable_sq hYmeas.aestronglyMeasurable).mpr hY2).integrable one_le_two
  have hexp : (fun ω => (Real.sqrt T * x T m ω c - μ T) ^ 2)
      = fun ω => ((Real.sqrt T * x T m ω c) ^ 2 - 2 * μ T * (Real.sqrt T * x T m ω c))
        + μ T ^ 2 := by
    ext ω; ring
  have i1 : Integrable (fun ω => (Real.sqrt T * x T m ω c) ^ 2
      - 2 * μ T * (Real.sqrt T * x T m ω c)) P := hY2.sub (hY.const_mul _)
  refine ⟨by rw [hexp]; exact i1.add (integrable_const _), ?_⟩
  -- E(Y - mu)^2 = E Y^2 - mu^2 <= E Y^2 <= E(sqrt(T) ||x||)^2 = E(sqrt(T) ||z||)^2 <= C.
  have hsec : ∫ ω, (Real.sqrt T * x T m ω c) ^ 2 ∂P ≤ C := by
    refine (integral_mono hY2 (hint T m) hle).trans ?_
    rw [hsame T m]
    refine le_trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun ω => ?_))) (hC T)
    exact (abs_of_nonneg (sq_nonneg _)).symm
  rw [hexp, integral_add i1 (integrable_const _), integral_sub hY2 (hY.const_mul _),
    integral_const_mul, hμ T m]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  nlinarith [sq_nonneg (μ T)]

/-- Hypothesis 3 of B8' for T C-hat under (P3a) and (P5): the sample covariance of
X_m = sqrt(T) (H_T(betahat_m) - H)_ac and Y_m = sqrt(T) (betahat_m - beta_0)_c over the
reference runs satisfies sqrt(M) (S_M - c_T) = O_p(1) uniformly in T and M >= 2. (P5) bounds
the variance of X_m and of the centred product; the variance of Y_m is bounded by (P3a)
(`second_moment_of_P3a`). -/
theorem sample_cov_rootM_Chat (X : ℕ → ℕ → Ω → ℝ) (x : ℕ → ℕ → Ω → E) (z : ℕ → Ω → E)
    (c : Fin p) (μX μY cov : ℕ → ℝ) {K : ℝ}
    (hXm : ∀ (T : ℕ) m, Measurable (X T m)) (hx : ∀ (T : ℕ) m, Measurable (x T m))
    (hind : ∀ T : ℕ, Pairwise fun m l => ProbabilityTheory.IndepFun
      (fun ω => (X T m ω, Real.sqrt T * x T m ω c))
      (fun ω => (X T l ω, Real.sqrt T * x T l ω c)) P)
    (hμX : ∀ (T : ℕ) m, ∫ ω, X T m ω ∂P = μX T)
    (hμY : ∀ (T : ℕ) m, ∫ ω, Real.sqrt T * x T m ω c ∂P = μY T)
    (hcov : ∀ (T : ℕ) m, ∫ ω, (X T m ω - μX T) * (Real.sqrt T * x T m ω c - μY T) ∂P = cov T)
    (hint : ∀ (T : ℕ) m, Integrable (fun ω => (Real.sqrt T * ‖x T m ω‖) ^ 2) P)
    (hsame : ∀ (T : ℕ) m, ∫ ω, (Real.sqrt T * ‖x T m ω‖) ^ 2 ∂P
      = ∫ ω, (Real.sqrt T * ‖z T ω‖) ^ 2 ∂P)
    (hP3a : UniformlyIntegrable P fun (T : ℕ) ω => (Real.sqrt T * ‖z T ω‖) ^ 2)
    (hX2 : ∀ (T : ℕ) m, Integrable (fun ω => (X T m ω - μX T) ^ 2) P ∧
      ∫ ω, (X T m ω - μX T) ^ 2 ∂P ≤ K)
    (hXY2 : ∀ (T : ℕ) m, Integrable
      (fun ω => ((X T m ω - μX T) * (Real.sqrt T * x T m ω c - μY T)) ^ 2) P ∧
      ∫ ω, ((X T m ω - μX T) * (Real.sqrt T * x T m ω c - μY T) - cov T) ^ 2 ∂P ≤ K) :
    UniformlyRootM P fun T M ω =>
      (1 / ((M : ℝ) - 1)) * ∑ m ∈ Finset.range M,
        (X T m ω - (1 / (M : ℝ)) * ∑ l ∈ Finset.range M, X T l ω)
        * (Real.sqrt T * x T m ω c
          - (1 / (M : ℝ)) * ∑ l ∈ Finset.range M, Real.sqrt T * x T l ω c) - cov T := by
  obtain ⟨K1, hK1⟩ := second_moment_of_P3a x z c μY hx hint hsame hP3a hμY
  exact sample_cov_rootM_of_second_moments X (fun T m ω => Real.sqrt T * x T m ω c) μX μY cov
    (K := max K K1) hXm
    (fun T m => measurable_const.mul ((measurable_pi_apply c).comp (hx T m))) hind hμX hμY hcov
    (fun T m => ⟨(hX2 T m).1, (hX2 T m).2.trans (le_max_left _ _)⟩)
    (fun T m => ⟨(hK1 T m).1, (hK1 T m).2.trans (le_max_right _ _)⟩)
    (fun T m => ⟨(hXY2 T m).1, (hXY2 T m).2.trans (le_max_left _ _)⟩)

/-- Hypothesis 3 of B8' for T Sigma-hat under (P3a) and (P5): the sample covariance of the
coordinates c and d of sqrt(T) (betahat_m - beta_0) over the reference runs satisfies
sqrt(M) (S_M - Sigma_T,cd) = O_p(1) uniformly in T and M >= 2. (P5) bounds the variance of the
centred product; the variances of the two coordinates are bounded by (P3a). -/
theorem sample_cov_rootM_Sigmahat (x : ℕ → ℕ → Ω → E) (z : ℕ → Ω → E) (c d : Fin p)
    (μ : Fin p → ℕ → ℝ) (cov : ℕ → ℝ) {K : ℝ} (hx : ∀ (T : ℕ) m, Measurable (x T m))
    (hind : ∀ T : ℕ, Pairwise fun m l => ProbabilityTheory.IndepFun
      (fun ω => (Real.sqrt T * x T m ω c, Real.sqrt T * x T m ω d))
      (fun ω => (Real.sqrt T * x T l ω c, Real.sqrt T * x T l ω d)) P)
    (hμ : ∀ i (T : ℕ) m, ∫ ω, Real.sqrt T * x T m ω i ∂P = μ i T)
    (hcov : ∀ (T : ℕ) m, ∫ ω, (Real.sqrt T * x T m ω c - μ c T)
      * (Real.sqrt T * x T m ω d - μ d T) ∂P = cov T)
    (hint : ∀ (T : ℕ) m, Integrable (fun ω => (Real.sqrt T * ‖x T m ω‖) ^ 2) P)
    (hsame : ∀ (T : ℕ) m, ∫ ω, (Real.sqrt T * ‖x T m ω‖) ^ 2 ∂P
      = ∫ ω, (Real.sqrt T * ‖z T ω‖) ^ 2 ∂P)
    (hP3a : UniformlyIntegrable P fun (T : ℕ) ω => (Real.sqrt T * ‖z T ω‖) ^ 2)
    (hXY2 : ∀ (T : ℕ) m, Integrable (fun ω => ((Real.sqrt T * x T m ω c - μ c T)
      * (Real.sqrt T * x T m ω d - μ d T)) ^ 2) P ∧
      ∫ ω, ((Real.sqrt T * x T m ω c - μ c T) * (Real.sqrt T * x T m ω d - μ d T) - cov T) ^ 2
        ∂P ≤ K) :
    UniformlyRootM P fun T M ω =>
      (1 / ((M : ℝ) - 1)) * ∑ m ∈ Finset.range M,
        (Real.sqrt T * x T m ω c
          - (1 / (M : ℝ)) * ∑ l ∈ Finset.range M, Real.sqrt T * x T l ω c)
        * (Real.sqrt T * x T m ω d
          - (1 / (M : ℝ)) * ∑ l ∈ Finset.range M, Real.sqrt T * x T l ω d) - cov T := by
  obtain ⟨Kc, hKc⟩ := second_moment_of_P3a x z c (μ c) hx hint hsame hP3a (hμ c)
  obtain ⟨Kd, hKd⟩ := second_moment_of_P3a x z d (μ d) hx hint hsame hP3a (hμ d)
  exact sample_cov_rootM_of_second_moments (fun T m ω => Real.sqrt T * x T m ω c)
    (fun T m ω => Real.sqrt T * x T m ω d) (μ c) (μ d) cov (K := max K (max Kc Kd))
    (fun T m => measurable_const.mul ((measurable_pi_apply c).comp (hx T m)))
    (fun T m => measurable_const.mul ((measurable_pi_apply d).comp (hx T m))) hind (hμ c)
    (hμ d) hcov
    (fun T m => ⟨(hKc T m).1,
      (hKc T m).2.trans ((le_max_left _ _).trans (le_max_right _ _))⟩)
    (fun T m => ⟨(hKd T m).1,
      (hKd T m).2.trans ((le_max_right _ _).trans (le_max_right _ _))⟩)
    (fun T m => ⟨(hXY2 T m).1, (hXY2 T m).2.trans (le_max_left _ _)⟩)

end Bias
