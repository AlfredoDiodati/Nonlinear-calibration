# New results to validate: bias-corrected IRF matching in the Model Confidence Set

This note collects only the results that are not taken from a source, so that each can be checked on its own. Results taken from the literature appear only as inputs, with the exact location in the source. Equation numbers in brackets, e.g. [3.3], refer to the full document `bias_expansion_requirements.md`.

Each item carries one label:

- **[S]** stated in a source that was read; the location is given.
- **[O]** own derivation; the proof is given here.
- **[I]** own inference from a sourced result; the source and the inference are given.
- **[D]** design choice; no proof is possible or needed.
- **[U]** standard result used without checking a specific source.

## 0. Notation

For one configuration of parameters (CoP) and one horizon $h$ (dropped when not needed): $IR_k = g(\hat{\boldsymbol\beta}_k)$ is the IRF from run $k$ of length $T$, where $\hat{\boldsymbol\beta}_k \in \mathbb R^p$ solves $s_T(\hat{\boldsymbol\beta}_k) = 0$ with $s_T(\boldsymbol\beta) = T^{-1}\sum_t q_t(\boldsymbol\beta)$. $\boldsymbol\beta_0$ solves $\mathbb E\,s_T(\boldsymbol\beta_0) = 0$, $IR^{true} = g(\boldsymbol\beta_0)$, $b = \mathbb E\,IR_k - IR^{true}$, $\sigma^2 = \operatorname{Var}(IR_k)$. $IR^d$ is the data IRF; $b_d$ is its finite-sample bias. $\overline{IR}$ and $\hat b$ are computed from $M$ reference runs independent of the $n$ MCS runs; $\hat b_d$ from the data alone. $c = M/(M+1)$.

Index conventions:

$$H_T(\boldsymbol\beta)_{ac} = \frac{\partial s_{T,a}(\boldsymbol\beta)}{\partial\beta_c} \tag{0.1}$$

$$R_T(\boldsymbol\beta)_{acd} = \frac{\partial^2 s_{T,a}(\boldsymbol\beta)}{\partial\beta_c\,\partial\beta_d} \tag{0.2}$$

with $H = \mathbb E\,H_T(\boldsymbol\beta_0)$, $R = \mathbb E\,R_T(\boldsymbol\beta_0)$ and $(R\circ\Sigma)_a = \sum_{c,d}R_{acd}\Sigma_{cd}$.

**Scope of $g$.** No result below uses that $g$ gives an impulse response. Sections 2 to 4 hold for any statistic of interest $g(\hat{\boldsymbol\beta})$, with $g: \mathbb R^p \to \mathbb R$, under the conditions stated on $g$:

- $g$ is a fixed map of $\boldsymbol\beta$ alone, the same for every run and every $T$. A statistic that also depends on another estimated quantity, such as the shock matrix $d$ of the local projections, is covered only once that quantity is part of $\boldsymbol\beta$ and estimated by (1.1) with it.
- $g$ satisfies the second-order Taylor bound of B1 near $\boldsymbol\beta_0$, which three continuous derivatives near $\boldsymbol\beta_0$ imply.
- For B8, $\nabla g$ and $\nabla^2 g$ are continuous at $\boldsymbol\beta_0$.
- For the exact-moment statements, $g(\hat{\boldsymbol\beta})$ is integrable and $T\,\mathbb E\rho_T \to 0$, with $\rho_T$ as in (3.1a); $T\,\mathbb E|\rho_T| \to 0$ is sufficient.

A vector of statistics is treated one coordinate at a time. The simplifications for least squares with a linear $g$ (B6, (3.1b) and its moment bound) use that $g$ is linear. For a nonlinear $g$ the term $\tfrac12\operatorname{tr}(\nabla^2 g\,\Sigma)$ stays in (3.1) and (3.10), and $T\,\mathbb E\rho_T \to 0$ is a condition to be checked for that $g$. In the Lean statements $g$ is any real-valued function on a finite-dimensional real space with these properties.

## 1. Inputs from the literature

**I1 [S]. MCS validity.** Seri et al. (2021), Section 4 (procedure, Sections 4.1–4.2), Assumptions A1 and A5, Theorem 2: coverage (1.5) of the full document holds if per-run losses are i.i.d. across runs, independent across CoPs, with finite mean (A1) and finite variance (A5).

**I2 [S]. Second-order expansion.** Bao and Ullah (2007), eqs. (2)–(3), p. 652, valid for non-i.i.d. observations, under Rilstone et al. (1996) Assumptions A–C, p. 374, and $\sqrt T$-consistency of $\hat{\boldsymbol\beta}$ (Bao and Ullah, 2007, p. 652):

$$\hat{\boldsymbol\beta} - \boldsymbol\beta_0 = \delta_1 + \delta_2 + O_p\!\left(T^{-3/2}\right) \tag{1.1}$$

$$\delta_1 = -H^{-1}s_T(\boldsymbol\beta_0) \tag{1.2}$$

$$\delta_2 = -H^{-1}\left(H_T(\boldsymbol\beta_0) - H\right)\delta_1 - \tfrac12 H^{-1}R\left[\delta_1\otimes\delta_1\right] \tag{1.3}$$

Correspondence: $\psi_T = s_T$, $H_1 = H_T$, $\overline{H_1} = H$, $H_2 = R_T$, $\overline{H_2} = R$, $Q = H^{-1}$, $V = H_T - H$, $a_{-1/2} = \delta_1$, $a_{-1} = \delta_2$. Bias of $\hat{\boldsymbol\beta}$ to order $T^{-1}$: $\mathbb E\,a_{-1}$ (eq. (4), p. 652), with $\mathbb E\,a_{-1/2} = 0$ because $\mathbb E\,\psi_T(\boldsymbol\beta_0) = 0$ (p. 652). Moments are approximate moments (footnote 1, p. 652).

*Scope.* For least squares, which covers the linear and the state-dependent local projection, (1.1) is not taken from I2. The remainder has the exact form (3.1b), and the orders $\delta_1 = O_p(T^{-1/2})$, $\delta_2 = O_p(T^{-1})$ and remainder $O_p(T^{-3/2})$ follow directly when $\|H_T^{-1}\|$, $\sqrt T\|H_T - H\|$ and $\sqrt T\|s_T(\boldsymbol\beta_0)\|$ are $O_p(1)$ (checked in Lean, `ols_expansion_orders`; `docs/lp_conditions.md`, 2.4). The method rests on Bao and Ullah (2007) only for estimators other than least squares.

**I3 [S]. Remainder technique.** Rilstone et al. (1996), Lemma 3.1, p. 376: mean value expansion with the Lipschitz bound of Assumption C, p. 374. Also p. 376: sample analogues of the bias evaluated at the estimate must be interpreted with care.

**I4 [S]. Moment bound.** Yokoyama (1980), Theorem 1, pp. 46–47: strictly stationary strong mixing, $\mathbb E X_1 = 0$, $\mathbb E|X_1|^{r+\delta} < \infty$ for some $r > 2$, $\delta > 0$, $\sum_{i\ge0}(i+1)^{r/2-1}\alpha(i)^{\delta/(r+\delta)} < \infty$ imply $\mathbb E|X_1 + \dots + X_n|^r \le K n^{r/2}$.

**I5 [S]. Block bootstrap.** Künsch (1989), abstract: consistency of block-bootstrap variance estimates if $\ell \to \infty$, $\ell/n \to 0$. Lahiri (2003): Section 4.3, p. 81 (resampling lag vectors for M-estimators); eq. (4.21), p. 82 (correct centring); pp. 170–171 (naive centring of the moving block bootstrap); Theorems 5.1–5.2, pp. 121–122 (bias and variance of block-bootstrap estimators of bias and variance, for moving, non-overlapping, circular and stationary block bootstrap), under Conditions $D_r$, $M_r$, p. 121.

**I6 [S]. Block length.** Politis and White (2004): flat-top window and eq. (8), p. 58; correlogram rule, footnote c, p. 59 ($c = 2$, $K_N = \max(5, \sqrt{\log_{10}N})$); $M = 2\hat m$, p. 59; circular bootstrap rule, Section 3.3, eqs. (11)–(14), p. 60. Patton, Politis and White (2009), item 1, p. 373: only $D_{SB}$ changes, to $2g(0)^2$.

**I7 [U].** De la Vallée-Poussin criterion for uniform integrability; Vitali's convergence theorem; Hölder's, Markov's and Chebyshev's inequalities; mean value theorem; mean value inequality for vector-valued functions on a convex set. In Lean the forms used here are proved or taken from Mathlib (`lean_proofs/Bias/StochasticOrder.lean`, `lean_proofs/Bias/SufficientConditions.lean`).

## 2. Targets and corrected losses

**T1 [O]. Expected naive loss.** From $IR_k = IR^{true} + b + e_k$ with $\mathbb E\,e_k = 0$, $\operatorname{Var}(e_k) = \sigma^2$, and $IR^d$ fixed:

$$\mathbb E\left(IR_k - IR^d\right)^2 = \left(IR^{true} - IR^d\right)^2 + \sigma^2 + b^2 + 2b\left(IR^{true} - IR^d\right) \tag{2.1}$$

Using $IR^{true} = \mathbb E\,IR_k - b$, the last three terms equal

$$N = \sigma^2 - b^2 + 2b\left(\mathbb E\,IR_k - IR^d\right) \tag{2.2}$$

*Check.* $2b(IR^{true} - IR^d) = 2b(\mathbb E\,IR_k - IR^d) - 2b^2$, so $b^2 + 2b(IR^{true} - IR^d) = -b^2 + 2b(\mathbb E\,IR_k - IR^d)$.

**T2 [O]. Coherence of targets.** Write $IR^d = IR^{true}_d + b_d + u_d$ with $\mathbb E\,u_d = 0$. Removing $b$ from the simulated side only targets $(IR^{true}_i - IR^d)^2$. Averaged over data draws its minimiser is not where $IR^{true}_i = IR^{true}_d$ but where $IR^{true}_i$ is close to $IR^{true}_d + b_d$. In the Monte Carlo, with data from CoP $0$ at the same length, $\mathbb E\,IR^d = IR^{true}_0 + b_0 = \mathbb E\,IR_{k,0}$, so the uncorrected target [2.5] is centred at CoP $0$ and the simulation-only correction is not. Coherent targets: [2.5] (bias kept on both sides) and [2.6] (bias removed from both sides).

**T3 [O]. Unbiasedness of the corrected losses.** Let $D$ denote $IR^d$ for loss [3.2] and $IR^{d*} = IR^d - \hat b_d$ for loss [3.3], and let $\mu = \mathbb E\,IR_k$. Since $IR_k$ is independent of the reference runs and of the data, with $\hat b = b$, $\hat b_d = b_d$ and the variance term at its expectation $\sigma^2$ (T5):

$$\mathbb E\left[\left(IR_k - D\right)^2 - \sigma^2 + b^2 - 2b\left(IR_k - D\right)\right] = \left(IR^{true} - D\right)^2 \tag{2.3}$$

*Proof.* $\mathbb E(IR_k - D)^2 = (\mu - D)^2 + \sigma^2$ and $\mathbb E[-2b(IR_k - D)] = -2b(\mu - D)$. The left side of (2.3) is $(\mu - D)^2 - 2b(\mu - D) + b^2 = (\mu - b - D)^2 = (IR^{true} - D)^2$. Without the bias terms, the left side is $(\mu - D)^2$, the target [2.5].

**T4 [O]. Conditional i.i.d. (A1).** Given the reference runs and the data, $\overline{IR}$, $\hat b$, $\hat b_d$ are constants, so each corrected loss is a fixed function of run $k$ only. Runs are i.i.d. (independent seeds, same design), so the losses are i.i.d. across $k$ conditionally. Independence across CoPs is ensured by independent seeds across CoPs and CoP-specific reference runs; these are sufficient, not necessary. A1 therefore holds conditionally on the reference runs and the data, and I1 applies to the conditional mean of the loss.

**T5 [O]. Variance term.** $IR_k$ and $\overline{IR}$ are independent with common mean $\mu$, and $\operatorname{Var}(\overline{IR}) = \sigma^2/M$:

$$\mathbb E\left(IR_k - \overline{IR}\right)^2 = \sigma^2 + \frac{\sigma^2}{M} = \frac{M+1}{M}\,\sigma^2 \tag{2.4}$$

so $c\,(IR_k - \overline{IR})^2$ is unbiased for $\sigma^2$. Its conditional mean given the reference runs is $c\,[\sigma^2 + (\mu - \overline{IR})^2]$, which differs from $\sigma^2$ by

$$\sigma^2 - c\left[\sigma^2 + \left(\mu - \overline{IR}\right)^2\right] = \frac{\sigma^2}{M+1} - c\left(\mu - \overline{IR}\right)^2 \tag{2.5}$$

This has mean $\sigma^2/(M+1) - c\,\sigma^2/M = 0$, using only independence and finite variance. Let $\mu_4$ be the fourth central moment of $IR_k$ and $\kappa = \mu_4/\sigma^4$. For the mean of $M$ i.i.d. variables,

$$\mathbb E\left(\overline{IR} - \mu\right)^4 = \frac{\mu_4 + 3(M-1)\sigma^4}{M^3} \tag{2.5a}$$

so

$$\operatorname{Var}\!\left(\left(\overline{IR} - \mu\right)^2\right) = \frac{\mu_4 + 3(M-1)\sigma^4}{M^3} - \frac{\sigma^4}{M^2} = \frac{2\sigma^4}{M^2} + \frac{(\kappa - 3)\sigma^4}{M^3} \tag{2.5b}$$

The standard deviation of (2.5) is $c\sqrt2\,\sigma^2/M$ to leading order for any distribution with finite fourth moment, and exactly $c\sqrt2\,\sigma^2/M$ under Gaussianity ($\kappa = 3$). The alternative, subtracting the reference sample variance $\hat\sigma^2$, leaves the gap $\sigma^2 - \hat\sigma^2$, whose variance is, exactly for $M \ge 2$ independent runs with common $\sigma^2$ and $\mu_4$,

$$\operatorname{Var}(\hat\sigma^2) = \frac{\mu_4}{M} - \frac{\sigma^4(M-3)}{M(M-1)} \tag{2.5c}$$

whose leading term is $(\kappa - 1)\sigma^4/M$: its standard deviation is of order $\sigma^2/\sqrt M$ and its constant grows with the kurtosis ($\sqrt{2}$ under Gaussianity).

*Checked in Lean:* `eq_2_5a`, `eq_2_5b`, `gap_variance`, `gap_sd_ratio`, and (2.5c) with $\mathbb E\,\hat\sigma^2 = \sigma^2$ in `sample_variance_moments`.

**T6 [O]. Errors not covered by the MCS.** The conditional mean of [3.3] minus target [2.6], from the bias terms at one horizon, is

$$\hat b^2 - b^2 - 2\left(\hat b - b\right)\left(\mu - IR^{d*}\right) \tag{2.6}$$

If $\mathbb E\,\hat b = b$ and $\hat b$ is independent of $IR^{d*}$ (true because the reference runs are independent of the data), its unconditional mean is $\operatorname{Var}(\hat b)$: the cross term has mean $-2\,\mathbb E(\hat b - b)\,\mathbb E(\mu - IR^{d*}) = 0$. The error $e_d = \hat b_d - b_d$ shifts $IR^{d*}$ by $-e_d$ for all CoPs. To first order in $e_d$, the loss differential between CoPs $i$ and $k$ changes by

$$2\,e_d\left(IR^{true}_i - IR^{true}_k\right) \tag{2.7}$$

This is exact, not only first order, because the differential $(IR^{true}_i)^2 - (IR^{true}_k)^2 - 2D(IR^{true}_i - IR^{true}_k)$ is linear in $D$.

*Proof.* $\partial_D\left[(IR^{true}_i - D)^2 - (IR^{true}_k - D)^2\right] = -2(IR^{true}_i - IR^{true}_k)$, and $\Delta D = -e_d$. The full document [3.5] has been corrected accordingly.

## 3. Bias of the simulated IRF

**B1 [O]. From the parameters to the IRF.** Assume $g$ satisfies the cubic Taylor bound [7.4a] on a ball around $\boldsymbol\beta_0$; three continuous derivatives near $\boldsymbol\beta_0$, or two with a Lipschitz second derivative, are sufficient. Let $\Sigma = \mathbb E\,\delta_1\delta_1'$ and

$$\rho_T = g(\hat{\boldsymbol\beta}) - g(\boldsymbol\beta_0) - \nabla g'(\delta_1 + \delta_2) - \tfrac12\,\delta_1'\nabla^2 g\,\delta_1 \tag{3.1a}$$

(a) *Stochastic.* $\rho_T = O_p(T^{-3/2})$.

(b) *Expansion moment.* Exactly, since $\mathbb E\,\delta_1 = 0$: $\mathbb E\left[\nabla g'(\delta_1 + \delta_2) + \tfrac12\,\delta_1'\nabla^2 g\,\delta_1\right] = \nabla g'\,\mathbb E\,\delta_2 + \tfrac12\operatorname{tr}(\nabla^2 g\,\Sigma)$.

(c) *Exact moment.* If $g(\hat{\boldsymbol\beta})$ is integrable and $T\,\mathbb E\rho_T \to 0$, then

$$b = \nabla g'\,\mathbb E\,\delta_2 + \tfrac12\operatorname{tr}\!\left(\nabla^2 g\,\Sigma\right) + o\!\left(T^{-1}\right) \tag{3.1}$$

and the error is $O(T^{-3/2})$ if $\sup_T T^{3/2}\,\mathbb E|\rho_T| < \infty$.

*Proof.* (a) Taylor's theorem with cubic remainder, I2 ($\hat{\boldsymbol\beta} - \boldsymbol\beta_0 - \delta_1 - \delta_2 = O_p(T^{-3/2})$) and $\sqrt T$-consistency (I2); the cross terms $\delta_1'\nabla^2 g\,(\hat{\boldsymbol\beta} - \boldsymbol\beta_0 - \delta_1)$ are $O_p(T^{-3/2})$. (b) Linearity of expectation. (c) $b$ minus the expansion bias of (b) is $\mathbb E\,\rho_T$, so, given that $g(\hat{\boldsymbol\beta})$ and the expansion terms are integrable, (3.1) holds if and only if $T\,\mathbb E\rho_T \to 0$. Lean states (c) with $T\,\mathbb E\rho_T \to 0$ (`B1_exact_bias_of_mean_remainder`) and under the sufficient condition $T\,\mathbb E|\rho_T| \to 0$ (`B1_exact_bias`).

*OLS with a linear $g$* (local-projection IRFs). With $\hat{\boldsymbol\beta} - \boldsymbol\beta_0 = -H_T^{-1}s_T(\boldsymbol\beta_0)$, exactly

$$\hat{\boldsymbol\beta} - \boldsymbol\beta_0 - \delta_1 - \delta_2 = -H_T^{-1}(H_T - H)\,H^{-1}(H_T - H)\,H^{-1}s_T(\boldsymbol\beta_0) \tag{3.1b}$$

and $\rho_T = \nabla g'$ times (3.1b). By $xyz \le (x^3 + y^3 + z^3)/3$, $\sup_{T \ge 1} T^{3/2}\,\mathbb E|\rho_T| < \infty$ when $\mathbb E\|H_T^{-1}\|^3$, $\mathbb E\|\sqrt T(H_T - H)\|^6$ and $\mathbb E\|\sqrt T s_T(\boldsymbol\beta_0)\|^3$ are bounded in $T$. The condition on $H_T^{-1}$, finite inverse moments of $X'X/T$, is the substantive one.

*Checked in Lean:* `B1_expansion_remainder`, `B1_expansion_bias`, `B1_exact_bias_of_mean_remainder`, `B1_exact_bias_of_P3` (with the integrability of $\delta_2$ and $\delta_1'\nabla^2 g\,\delta_1$ derived from (P3a) and (P3b) of the full document), `B1_exact_bias`, `B1_remainder_rate`, `B1_ols_remainder`, `B1_ols_remainder_moment`.

**B2 [O]. Second term of (1.3).** $\mathbb E\left[-\tfrac12 H^{-1}R[\delta_1\otimes\delta_1]\right] = -\tfrac12 H^{-1}v$, with

$$v = R\circ\Sigma \tag{3.2}$$

because $R$ is non-random and $(R[\delta_1\otimes\delta_1])_a = \sum_{c,d}R_{acd}\delta_{1,c}\delta_{1,d}$.

**B3 [O]. Hessian evaluated at the estimate (Proposition A.1 of the full document).** Let $C$ be the exact covariance

$$C_a = \sum_c\operatorname{Cov}\!\left(H_T(\hat{\boldsymbol\beta})_{ac},\ \hat\beta_c\right) \tag{3.3}$$

and $\tilde C_a = \mathbb E\left[(H_T(\boldsymbol\beta_0) - H)\,\delta_1\right]_a + v_a$ its expansion counterpart.

(a) *Stochastic.* Under Rilstone et al. Assumptions A–C, $\sqrt T$-consistency (I2), $R_T(\boldsymbol\beta_0) - R = O_p(T^{-1/2})$ and $H_T(\boldsymbol\beta_0) - H = O_p(T^{-1/2})$, (3.6) below holds with an $O_p(T^{-3/2})$ remainder.

(b) *Exact moment.* Under the hypotheses of (a) with $R_T(\boldsymbol\beta_0) \to R$ in probability in place of $R_T(\boldsymbol\beta_0) - R = O_p(T^{-1/2})$, if $T\|\delta_1\|^2$ and the entries of $T(H_T(\hat{\boldsymbol\beta}) - H)(\hat{\boldsymbol\beta} - \boldsymbol\beta_0)'$ and $T(H_T(\boldsymbol\beta_0) - H)\delta_1'$ are uniformly integrable over $T$ (the entries of $T\delta_1\delta_1'$ are then uniformly integrable, being bounded by $T\|\delta_1\|^2$), $\sup_T\mathbb E\|\sqrt T(H_T(\hat{\boldsymbol\beta}) - H)\| < \infty$, and $\sqrt T(\mathbb E\hat{\boldsymbol\beta} - \boldsymbol\beta_0) \to 0$ (B7), then

$$T\left(C_a - \tilde C_a\right) \to 0 \tag{3.4}$$

*Proof.*

Step 1 (I3, I7). Mean value theorem and Assumption C:

$$H_T(\hat{\boldsymbol\beta})_{ac} = H_T(\boldsymbol\beta_0)_{ac} + \sum_d R_T(\boldsymbol\beta_0)_{acd}(\hat{\boldsymbol\beta} - \boldsymbol\beta_0)_d + r_{ac} \tag{3.5}$$

with $|r_{ac}| \le \|\hat{\boldsymbol\beta} - \boldsymbol\beta_0\|^2\,\bar M_T$, $\bar M_T = T^{-1}\sum_t M_t = O_p(1)$ since $\mathbb E|M_t| \le C$, so $r = O_p(T^{-1})$.

Step 2. $\hat{\boldsymbol\beta} - \boldsymbol\beta_0 = \delta_1 + O_p(T^{-1})$ by (1.1), and $R_T(\boldsymbol\beta_0) - R = O_p(T^{-1/2})$. Hence $\sum_d R_T(\boldsymbol\beta_0)_{acd}(\hat{\boldsymbol\beta} - \boldsymbol\beta_0)_d = \sum_d R_{acd}\delta_{1,d} + O_p(T^{-1})$.

Step 3. Multiply $H_T(\hat{\boldsymbol\beta})_{ac} - H_{ac} = (H_T(\boldsymbol\beta_0)_{ac} - H_{ac}) + \sum_d R_{acd}\delta_{1,d} + O_p(T^{-1})$ by $(\hat{\boldsymbol\beta} - \boldsymbol\beta_0)_c = \delta_{1,c} + O_p(T^{-1})$. All products other than the two leading ones are $O_p(T^{-3/2})$:

$$\left(H_T(\hat{\boldsymbol\beta})_{ac} - H_{ac}\right)(\hat{\boldsymbol\beta} - \boldsymbol\beta_0)_c = \left(H_T(\boldsymbol\beta_0)_{ac} - H_{ac}\right)\delta_{1,c} + \sum_d R_{acd}\delta_{1,d}\delta_{1,c} + O_p\!\left(T^{-3/2}\right) \tag{3.6}$$

Steps 1–3 prove (a). Step 4 proves (b).

Step 4 (I7). Steps 1–3 with $R_T(\boldsymbol\beta_0) - R = o_p(1)$ give (3.6) with an $o_p(T^{-1})$ remainder. Sum (3.6) over $c$ and multiply by $T$. The difference between the two sides tends to zero in probability. Both sides are uniformly integrable by hypothesis, and by Vitali their expectations differ by $o(1)$. The left side has expectation $T\,\mathbb E[(H_T(\hat{\boldsymbol\beta}) - H)(\hat{\boldsymbol\beta} - \boldsymbol\beta_0)]_a$, the right side $T\tilde C_a$. Finally, $C_a = \mathbb E[(H_T(\hat{\boldsymbol\beta}) - H)(\hat{\boldsymbol\beta} - \mathbb E\hat{\boldsymbol\beta})]_a$ differs from that cross moment by $\mathbb E[(H_T(\hat{\boldsymbol\beta}) - H)(\mathbb E\hat{\boldsymbol\beta} - \boldsymbol\beta_0)]_a$, and $T$ times this is at most $\mathbb E\|\sqrt T(H_T(\hat{\boldsymbol\beta}) - H)\|\cdot\sqrt T\|\mathbb E\hat{\boldsymbol\beta} - \boldsymbol\beta_0\| = O(1)\cdot o(1)$.

*Sufficient conditions.* $R_T(\boldsymbol\beta_0) - R = O_p(T^{-1/2})$ holds if the autocovariances of $\nabla^2 q_t(\boldsymbol\beta_0)$ are summable (Chebyshev; checked in Lean, `P1_of_summable_autocovariances`). The hypotheses of (b), and the order of $H_T(\boldsymbol\beta_0) - H$ in (a), hold if, for some $\varepsilon > 0$, $\sup_T\mathbb E\|\sqrt T X\|^{2+\varepsilon} < \infty$ for $X = \hat{\boldsymbol\beta} - \boldsymbol\beta_0$, $\delta_1$, $H_T(\hat{\boldsymbol\beta}) - H$ and $H_T(\boldsymbol\beta_0) - H$: by Hölder's inequality each product is bounded in $L^{1+\varepsilon/2}$ uniformly in $T$, and Markov's inequality gives the orders.

*Checked in Lean:* (a) as stated, `B3_expansion_remainder` (for (3.6) summed over $c$), and with $R_T(\boldsymbol\beta_0) \to R$ in probability, giving an $o_p(T^{-1})$ remainder, `B3_expansion_remainder_of_tendsto`, both taking $\sqrt T$-consistency and deriving $\delta_1 = O_p(T^{-1/2})$ from it and (1.1) (`bounded_scaled_delta1`); (b) with the uniform-integrability hypotheses as stated, `B3_exact_covariance_of_uniformlyIntegrable`, which derives the uniform integrability of the entries of $T\delta_1\delta_1'$ from that of $T\|\delta_1\|^2$, and under the moment conditions above, `B3_exact_covariance`.

**B4 [O]. Bias formula.** From (1.3), B2 and the definition of $\tilde C$, exactly $\mathbb E\,\delta_2 = -H^{-1}(\tilde C - v) - \tfrac12 H^{-1}v$, and with (3.4):

$$\mathbb E\,\delta_2 = -H^{-1}C + \tfrac12 H^{-1}v + o\!\left(T^{-1}\right) \tag{3.7}$$

With (3.1):

$$b = \nabla g'\,H^{-1}\left(\tfrac12 v - C\right) + \tfrac12\operatorname{tr}\!\left(\nabla^2 g\,\Sigma\right) + o\!\left(T^{-1}\right) \tag{3.8}$$

where $C$ is the exact covariance (3.3). By B7, $\Sigma$ can be replaced by $\operatorname{Var}(\hat{\boldsymbol\beta})$ in $v = R\circ\Sigma$ and in the trace without changing the error order, so every moment on the right of (3.8) is an exact moment of an observable quantity, which is what the reference runs estimate.

*Checked in Lean:* `B4_mean_delta2`, `B4_exact_bias_formula`, `sigma_replacement`.

**B5 [O]. Invariance to scaling of the criterion.** Replacing $s_T$ by $\lambda s_T$, $\lambda \neq 0$, multiplies $H$, $R$, $C$ and $v$ by $\lambda$ and leaves $\Sigma$ unchanged, so $H^{-1}(\tfrac12 v - C)$ and (3.8) are unchanged.

**B6 [O]. OLS case.** With $s_T(\boldsymbol\beta) = T^{-1}\sum_t x_t(x_t'\boldsymbol\beta - y_t)$, $H_T = T^{-1}\sum_t x_t x_t'$ does not depend on $\boldsymbol\beta$, so $R_T = 0$, $v = 0$, and $C_a = \sum_c\operatorname{Cov}(H_{T,ac}, \hat\beta_c)$. If $g$ is linear, $\nabla^2 g = 0$ and $b = -\nabla g'H^{-1}C + o(T^{-1})$.

**B7 [O]. Variance of the estimator (Proposition B.1).** If $\sqrt T(\hat{\boldsymbol\beta} - \boldsymbol\beta_0 - \delta_1) \to 0$ in probability (implied by (1.1)), $\mathbb E\,\delta_1 = 0$, and $\|\sqrt T\delta_1\|^2$ and $\|\sqrt T(\hat{\boldsymbol\beta} - \boldsymbol\beta_0)\|^2$ are uniformly integrable over $T$, then

$$\operatorname{Var}(\hat{\boldsymbol\beta}) = \Sigma + o\!\left(T^{-1}\right) \tag{3.9}$$

*Proof.* $\sqrt T(\hat{\boldsymbol\beta} - \boldsymbol\beta_0) - \sqrt T\delta_1 \to 0$ in probability by hypothesis. By Vitali (I7), $T\,\mathbb E[(\hat{\boldsymbol\beta} - \boldsymbol\beta_0)(\hat{\boldsymbol\beta} - \boldsymbol\beta_0)'] - T\,\mathbb E[\delta_1\delta_1'] \to 0$ and $\sqrt T(\mathbb E\hat{\boldsymbol\beta} - \boldsymbol\beta_0) - \sqrt T\,\mathbb E\delta_1 \to 0$, with $\mathbb E\delta_1 = 0$. Hence $(\mathbb E\hat{\boldsymbol\beta} - \boldsymbol\beta_0)(\mathbb E\hat{\boldsymbol\beta} - \boldsymbol\beta_0)' = o(T^{-1})$, and $\operatorname{Var}(\hat{\boldsymbol\beta})$, the second-moment matrix minus this product, equals $\Sigma + o(T^{-1})$.

*Sufficient conditions.* $\sup_T\mathbb E\|\sqrt T s_T(\boldsymbol\beta_0)\|^{2+\varepsilon} < \infty$ (from I4 with $r = 2 + \varepsilon$) and $\sup_T\mathbb E\|\sqrt T(\hat{\boldsymbol\beta} - \boldsymbol\beta_0)\|^{2+\varepsilon} < \infty$ for some $\varepsilon > 0$ give the uniform integrability by the de la Vallée-Poussin criterion (I7), since $\sqrt T\delta_1 = -H^{-1}\sqrt T s_T(\boldsymbol\beta_0)$.

*Checked in Lean:* with the uniform-integrability hypotheses, `B7_variance_of_uniformlyIntegrable` and `B7_mean_tendsto_zero_of_uniformlyIntegrable`; under the moment conditions, `B7_variance` and `B7_mean_tendsto_zero`.

**B8 [O]. Accuracy of the plug-in estimator (Proposition C.1).** With $\hat b = F(\bar{\boldsymbol\beta}, \hat H, \hat R, \hat C, \hat\Sigma)$ computed from $M$ reference runs, where

$$F(\boldsymbol\beta, H, R, C, \Sigma) = \nabla g(\boldsymbol\beta)'H^{-1}\left(\tfrac12 R\circ\Sigma - C\right) + \tfrac12\operatorname{tr}\!\left(\nabla^2 g(\boldsymbol\beta)\Sigma\right) \tag{3.10}$$

with $\bar{\boldsymbol\beta}$, $\hat H$, $\hat R$ the sample means over the reference runs of $\hat{\boldsymbol\beta}_m$, $H_T(\hat{\boldsymbol\beta}_m)$, $R_T(\hat{\boldsymbol\beta}_m)$, and $\hat\Sigma$, $\hat C_a = \sum_c\widehat{\operatorname{Cov}}(H_T(\hat{\boldsymbol\beta}_m)_{ac}, \hat\beta_{m,c})$ the sample covariances with divisor $M - 1$. Hypotheses:

1. those of B1(c), B3(b) and B7; $H$ invertible; $\nabla g$ and $\nabla^2 g$ continuous at $\boldsymbol\beta_0$; the reference runs i.i.d.;
2. $\{R_T(\hat{\boldsymbol\beta})\}_T$ uniformly integrable; with Assumption C, consistency and $R_T(\boldsymbol\beta_0) \to R$ in probability (B3(b)), this gives $R_T(\hat{\boldsymbol\beta}) \to R$ in probability;
3. for the rate in $M$: the second moments of the entries of $\sqrt T(H_T(\hat{\boldsymbol\beta}) - H)$, and the variances of the entries of $T(\hat{\boldsymbol\beta} - \boldsymbol\beta_0)(\hat{\boldsymbol\beta} - \boldsymbol\beta_0)'$ and $T(H_T(\hat{\boldsymbol\beta}) - H)(\hat{\boldsymbol\beta} - \boldsymbol\beta_0)'$, are bounded in $T$; $\sup_T\mathbb E\|\sqrt T(\hat{\boldsymbol\beta} - \boldsymbol\beta_0)\|^4 < \infty$ and $\sup_T\mathbb E\|\sqrt T(H_T(\hat{\boldsymbol\beta}) - H)\|^4 < \infty$ are sufficient (Cauchy–Schwarz). The second moments of $\sqrt T(\hat{\boldsymbol\beta} - \boldsymbol\beta_0)$, also used in Step 2, are bounded by the uniform integrability in B7.

Then $T(\hat b - b) = A_{T,M} + B_{T,M}$ with

$$\sup_{M \ge 2} P\left(|A_{T,M}| > \eta\right) \xrightarrow[T \to \infty]{} 0 \ \ \forall \eta > 0, \qquad \sup_{T,\ M \ge 2} P\left(\sqrt M\,|B_{T,M}| > K\right) \xrightarrow[K \to \infty]{} 0 \tag{3.11}$$

that is, $\hat b - b = o_p(T^{-1}) + O_p(M^{-1/2}T^{-1})$, the first term uniformly in $M$ and the second uniformly in $T$.

*Proof.*

Step 1. $F$ is linear in $(C, \Sigma)$: $F = \sum_k \phi_k(\boldsymbol\beta, H, R)\,m_k$ with $m = (C, \Sigma)$, and the coefficients $\phi_k$ are continuous at $(\boldsymbol\beta_0, H, R)$ because $H$ is invertible and $\nabla g$, $\nabla^2 g$ are continuous.

Step 2. $\hat C$ and $\hat\Sigma$ are unbiased for $C$ and $\operatorname{Var}(\hat{\boldsymbol\beta})$. Under hypothesis 3, $T(\hat C - C)$ and $T(\hat\Sigma - \operatorname{Var}\hat{\boldsymbol\beta})$ have variance $O(M^{-1})$ uniformly in $T$ (Chebyshev for the mean of the products, Markov for the product of the two sample means). With the coefficients at the true values they form $B_{T,M}$.

Step 3. $\mathbb E|\bar{\boldsymbol\beta} - \boldsymbol\beta_0| \le \mathbb E|\hat{\boldsymbol\beta} - \boldsymbol\beta_0|$ for every $M$, and likewise for $\hat H$ and $\hat R$; the right sides tend to zero (B7, the bound on $\mathbb E\|\sqrt T(H_T(\hat{\boldsymbol\beta}) - H)\|$ of B3(b), and hypothesis 2 with Vitali). So $(\bar{\boldsymbol\beta}, \hat H, \hat R)$ converges in probability uniformly in $M$, and so does $\phi(\bar{\boldsymbol\beta}, \hat H, \hat R)$. Its error multiplies $T m$, which is bounded, plus $T(\hat m - m)$, which is uniformly $O_p(1)$: an $o_p(1)$ term uniformly in $M$, put in $A_{T,M}$.

Step 4. $T(F(\boldsymbol\beta_0, H, R, C, \operatorname{Var}\hat{\boldsymbol\beta}) - b) \to 0$ by (3.8) and B7; this deterministic term also goes in $A_{T,M}$.

*Checked in Lean:* `B8_plugin` (the decomposition for any estimator linear in the moments with continuous coefficients), `Fplug_linear` and `phiPlug_continuousAt` (Step 1), `sample_cov_rootM_of_second_moments` (Step 2 under hypothesis 3), `sample_cov_rootM_Chat` and `sample_cov_rootM_Sigmahat` (Step 2 for $\hat C$ and $\hat\Sigma$, with the second moments of $\sqrt T(\hat{\boldsymbol\beta} - \boldsymbol\beta_0)$ from the uniform integrability in B7, `second_moment_of_P3a`) and `sample_cov_rootM` (under fourth moments), `sample_mean_uniformlyToZero` and `uniformlyConsistent_pi` (Step 3), with the convergence of the sample means from (P3a), (P3b) and (P4) of the full document in `hyp2_beta`, `hyp2_H`, `hyp2_R` and `hyp2_sample_mean`, and $R_T(\hat{\boldsymbol\beta}) \to R$ in `P4_tendsto_of_P1`.

## 4. Bias of the data IRF

Data rows: lag vectors $Y_1, \dots, Y_{n_0}$; $\hat{\boldsymbol\beta}_d$ solves $\sum_{t=1}^{n_0}q_t(\hat{\boldsymbol\beta}_d) = 0$ on exactly these rows. Draw $b$ of the circular block bootstrap (block length $\ell$, $\lceil n_0/\ell\rceil$ uniform starting points on the circle, first $n_0$ lag vectors kept) gives counts $W_{b,tt}$ and the estimate $\hat{\boldsymbol\beta}^*_b$, which solves $\sum_t W_{b,tt}\,q_t(\hat{\boldsymbol\beta}^*_b) = 0$.

**DB1 [O]. Expected counts.** $\mathbb E^*[W_b] = I$.

*Proof.* The $j$-th element of a block with uniform starting point $I$ on the circle is $Y_{I + j - 1 \bmod n_0}$, which is uniform on $\{Y_1, \dots, Y_{n_0}\}$. Each of the $n_0$ kept positions is therefore filled by $Y_t$ with probability $1/n_0$, and $\mathbb E^*[W_{b,tt}] = n_0\cdot n_0^{-1} = 1$. Off-diagonal entries are zero by construction. This fails for the moving block bootstrap, whose starting points are uniform on $\{1, \dots, n_0 - \ell + 1\}$ without wrapping.

**DB2 [O]. Control variate.** Define, with $\hat H_d = n_0^{-1}\sum_t\nabla q_t(\hat{\boldsymbol\beta}_d)$,

$$L^*_b = \hat{\boldsymbol\beta}_d - \hat H_d^{-1}\frac{1}{n_0}\sum_{t=1}^{n_0}W_{b,tt}\,q_t(\hat{\boldsymbol\beta}_d) \tag{4.1}$$

Then $\mathbb E^*[L^*_b] = \hat{\boldsymbol\beta}_d$, and the estimator

$$\hat b_d = \frac1B\sum_{b=1}^B\left[g(\hat{\boldsymbol\beta}^*_b) - g(\hat{\boldsymbol\beta}_d) - \nabla g(\hat{\boldsymbol\beta}_d)'\left(L^*_b - \hat{\boldsymbol\beta}_d\right)\right] \tag{4.2}$$

has, for every $B$,

$$\mathbb E^*\!\left[\hat b_d\right] = \mathbb E^*\!\left[g(\hat{\boldsymbol\beta}^*)\right] - g(\hat{\boldsymbol\beta}_d) \tag{4.3}$$

*Proof.* By DB1, $\mathbb E^*[\sum_t W_{b,tt}q_t(\hat{\boldsymbol\beta}_d)] = \sum_t q_t(\hat{\boldsymbol\beta}_d) = 0$, so $\mathbb E^*[L^*_b - \hat{\boldsymbol\beta}_d] = 0$ and the subtracted term has bootstrap mean zero. Two conditions are used: DB1, and every bootstrap row being a data row, so that the same $q_t(\hat{\boldsymbol\beta}_d)$ appear in both sums (data-built regressors such as state weights computed once on the data).

*Variance reduction for OLS with linear $g$ [O].* By DB3 and $A^{-1} - B^{-1} = -A^{-1}(A - B)B^{-1}$, the summand of (4.2) is exactly

$$g(\hat{\boldsymbol\beta}^*_b) - g(L^*_b) = -\nabla g'\left(\frac{X'W_bX}{n_0}\right)^{-1}\frac{X'W_bX - X'X}{n_0}\left(L^*_b - \hat{\boldsymbol\beta}_d\right) \tag{4.4}$$

$(X'W_bX - X'X)/n_0$ is the bootstrap fluctuation of a sample mean, $O_p(n_0^{-1/2})$ under the bootstrap (I5, Künsch), and $L^*_b - \hat{\boldsymbol\beta}_d = (X'X)^{-1}X'W_bu$ is $O_p(n_0^{-1/2})$ for the same reason. So the corrected summand is $O_p(n_0^{-1})$, while the plain summand $g(\hat{\boldsymbol\beta}^*_b) - g(\hat{\boldsymbol\beta}_d) = \nabla g'(L^*_b - \hat{\boldsymbol\beta}_d) + (4.4)$ is $O_p(n_0^{-1/2})$. The ratio of Monte Carlo standard errors is therefore of order $n_0^{-1/2}$, provided $n_0^2\,\mathbb E^*[(4.4)^2]$ is bounded and $n_0\,\mathbb E^*[(\nabla g'(L^*_b - \hat{\boldsymbol\beta}_d))^2]$ is bounded away from zero; orders in probability alone do not bound these moments, and the first can fail when $X'W_bX$ is near singular with non-negligible bootstrap probability. Checked in Lean: the orders of the two summands from the inputs above (`DB2_summand_orders`), and the ratio of the variances, at most $(8K/c)/n_0$ for large $n_0$ when $n_0^2\,\mathbb E^*[(4.4)^2] \le K$ and $n_0\,\mathbb E^*[(\nabla g'(L^*_b - \hat{\boldsymbol\beta}_d))^2] \ge c > 0$ (`DB2_variance_ratio`). The constant is not derived; the measured ratios (0.27 and 0.43, reported by the implementing session) are consistent with this order. For nonlinear $g$ the same holds with an extra $O_p(n_0^{-1})$ term from the curvature of $g$.

**DB3 [O]. OLS form of (4.1).** With $q_t(\boldsymbol\beta) = x_t(x_t'\boldsymbol\beta - y_t)$ and $u = y - X\hat{\boldsymbol\beta}_d$: $q_t(\hat{\boldsymbol\beta}_d) = -x_tu_t$, $\hat H_d = X'X/n_0$, so $L^*_b = \hat{\boldsymbol\beta}_d + (X'X)^{-1}X'W_bu$, and $\hat{\boldsymbol\beta}^*_b$ solves $X'W_bX\hat{\boldsymbol\beta}^*_b = X'W_by$.

**DB4 [I]. Choice of the direct bootstrap over the expansion with bootstrap moments.** Source: Lahiri (2003), Theorem 5.1(a)–(b) and Theorem 5.2(a)–(b), pp. 121–122: the block-bootstrap estimators of the bias and of the variance of a smooth function of means both have bias $n^{-1}\ell^{-1}A_j + o(n^{-1}\ell^{-1})$ and variance of order $n^{-3}\ell$. Inference: since the target bias and variance are both of order $n^{-1}$, both estimators have relative bias of order $\ell^{-1}$ and relative noise of order $(\ell/n)^{1/2}$, so rebuilding the bias from bootstrap second moments through (3.8) is not more accurate to first order than (4.3). The theorems are for smooth functions of sample means; applying them to the OLS IRF uses that OLS is such a function.

**DB5 [I]. Order of the block length.** Minimising relative squared bias $\ell^{-2}$ plus relative variance $\ell/n$ gives $\ell \propto n^{1/3}$; with $n_d = 188$, $\ell \approx 5$–$6$ and both relative errors near 20%. Constants are not computed; the 20% is an order-of-magnitude statement.

## 5. Design choices [D]

- **D1.** Block length: rule I6 applied to each series $q_{t,a}(\hat{\boldsymbol\beta}_d)$ for all regressions $h$ and coefficients $a$ with $\partial g_h/\partial\beta_a \neq 0$; $\ell$ = median, rounded (halves up); sensitivity reported for $\ell \pm 2$. I6 is derived for the variance of a scalar mean, not for the bias of a nonlinear statistic, so only its order is justified.
- **D2.** $K_N = \max(5, \lceil\sqrt{\log_{10}N}\rceil)$: the ceiling is added because I6 does not state how to make $K_N$ an integer.
- **D3.** Stopping rule: $B$ from 500 in steps of 500 until the Monte Carlo standard error of the summand of (4.2) is at most $0.01$ times the bootstrap standard deviation of $g(\hat{\boldsymbol\beta}^*_b)$, for every horizon and response.
- **D4.** Repeating the Monte Carlo with $M$ doubled to check the reference sampling error.

## 6. Items flagged and their resolution

- **F1. Sign of [3.5].** Confirmed wrong in the full document and corrected there: the change is $+2(\hat b_d - b_d)(IR^{true}_i - IR^{true}_k)$, exactly (T6).
- **F2. B3 Step 4 and B8 Step 3.** (Superseded by F6 for B3 Step 4 and for the form of (3.11).) B3 Step 4 held in the approximate-moment sense, but its proof used $\operatorname{Var}(H_T(\boldsymbol\beta_0)) = O(T^{-1})$, which was not among the assumptions. B8 Step 3 had used approximate-moment orders for quantities that the reference averages estimate as exact moments; with exact moments, the shifts are weaker ($o(T^{-1/2})$, $O(T^{-1/2})$, $o(1)$) but still enough for the proof of (3.11), because they multiply derivatives of order $T^{-1}$. Two conditions are added in B8 and in the checklist of the full document: $\sup_T\mathbb E\|\sqrt T(H_T(\boldsymbol\beta_0) - H)\|^{2+\varepsilon} < \infty$ and uniform integrability of $R_T(\hat{\boldsymbol\beta})$. For OLS both reduce to conditions already present ($H_T$ does not depend on $\boldsymbol\beta$; $R_T = 0$). Appendix C of the full document is corrected accordingly.
- **F3. Gaussianity in T5.** The zero mean of the gap holds under finite variance alone. The leading-order standard deviation $\sqrt2\,\sigma^2/M$ holds under a finite fourth moment alone (2.5b). The standard deviation of the alternative depends on the kurtosis at leading order. The full document now states this.
- **F4. Variance reduction in DB2.** Proved for OLS up to order, (4.4): ratio of Monte Carlo standard errors $O(n_0^{-1/2})$. The constant is not derived. (Condition corrected in F12.)
- **F6. B1, B3, B4 and B8 restated with exact moments.** The earlier versions stated orders "in the approximate-moment sense", which has no checkable definition, while $b$ and the moments the reference runs estimate are exact moments. Changes, all checked in Lean (`lean_proofs/`); the full derivation is in `precise_statements_B1_B3_B8.md`:
  - B1: (3.1) now concerns the exact bias $b$ and was stated under $g(\hat{\boldsymbol\beta})$ integrable and $T\,\mathbb E|\rho_T| \to 0$, with $\rho_T$ the remainder (3.1a); F9 replaces this by $T\,\mathbb E\rho_T \to 0$, necessary and sufficient, with $T\,\mathbb E|\rho_T| \to 0$ sufficient. The claim that the omitted terms are $O(T^{-3/2})$ in the approximate-moment sense is dropped; nothing downstream used it. For OLS with a linear $g$, the remainder has the exact form (3.1b), and a sufficient condition is bounded $\mathbb E\|H_T^{-1}\|^3$, $\mathbb E\|\sqrt T(H_T - H)\|^6$ and $\mathbb E\|\sqrt T s_T(\boldsymbol\beta_0)\|^3$.
  - B3: (3.4) was $C = \tilde C + O(T^{-3/2})$ in the approximate-moment sense; it is now the exact statement $T(C - \tilde C) \to 0$, stated at that point under moments of order $2 + \varepsilon$ and B7; F9 replaces the moments by the uniform-integrability properties they imply. The old Step 4, and the condition on $\operatorname{Var}(H_T(\boldsymbol\beta_0))$ that F2 added to it, are replaced by the uniform-integrability argument that was Step 1 of B8.
  - B4: (3.7) and (3.8) hold with the exact covariance $C$, with error $o(T^{-1})$, and $\Sigma$ may be replaced by $\operatorname{Var}(\hat{\boldsymbol\beta})$.
  - B8: (3.11) was $o(T^{-1}) + O_p(M^{-1/2}T^{-1})$. The first term is random, because it contains the plug-in errors of $\bar{\boldsymbol\beta}$, $\hat H$ and $\hat R$, so it is $o_p(T^{-1})$, and it holds uniformly in $M$; the second holds uniformly in $T$. The $M^{-1/2}$ rate is proved under fourth moments of $\sqrt T(\hat{\boldsymbol\beta} - \boldsymbol\beta_0)$ and $\sqrt T(H_T(\hat{\boldsymbol\beta}) - H)$ (new hypothesis 3). The Monte Carlo error of $\hat R$, earlier given as $O_p(M^{-1/2})$, is not needed: $\hat R \to R$ in probability uniformly in $M$ suffices. The condition $\sup_T\mathbb E\|\sqrt T(H_T(\boldsymbol\beta_0) - H)\|^{2+\varepsilon} < \infty$ added in F2 now enters through B3(b).
  - The full document (`bias_expansion_requirements.md`) is updated to match: (5.4) with the remainder condition (5.4a) and a new checklist item in Section 7.4, Proposition A.1 in the form of B3, (5.9) with exact moments, (5.11) and Proposition C.1 in the form of B8, the fourth-moment item in Section 7.3, Section 8 rewritten, and Appendix E with the OLS bound (E.5)–(E.6).
- **F8. Section 4 of the full document.** F3 stated that the full document gives the non-Gaussian version of the standard deviations; it did not. It now does.
- **F9. Properties used and sufficient conditions.** The hypotheses of B1(c), B3, B7, B8 and B9 are now the properties their proofs use; the moment bounds under which they were stated are listed after each result as sufficient conditions. Lean checks each of these results twice: with the property as hypothesis, and with the sufficient condition, through a lemma that it implies the property. These hypotheses are not shown to be necessary for the conclusions; the only one that is necessary and sufficient is $T\,\mathbb E\rho_T \to 0$ for (3.1). Changes: B1(c) uses $T\,\mathbb E\rho_T \to 0$, with $T\,\mathbb E|\rho_T| \to 0$ sufficient; B1 uses the cubic Taylor bound [7.4a], with three continuous derivatives sufficient; B3(a) uses $R_T(\boldsymbol\beta_0) - R = O_p(T^{-1/2})$, with summable autocovariances of $\nabla^2 q_t(\boldsymbol\beta_0)$ sufficient, and Step 4 uses only $R_T(\boldsymbol\beta_0) \to R$ in probability; B3(b) and B7 use uniform integrability of the products and squared norms, with moments of order $2 + \varepsilon$ sufficient; B8 hypothesis 3 uses bounded second moments and variances of the products, with fourth moments sufficient; B9 uses $s_T(\boldsymbol\beta_0) = O_p(T^{-1/2})$, with the moment bound of order $2 + \varepsilon$ sufficient. In the full document, Section 7.1 no longer calls stationarity from $t = 0$ needed, and the fourth-moment item of Section 7.5 is labelled sufficient for A5. The full document is changed accordingly: Section 7.3 lists the properties (P1)–(P5) and then the sufficient conditions, Section 7.4 states the Taylor bound [7.4a] and $T\,\mathbb E\rho_T \to 0$, Propositions A.1–D.1 are stated with (P1)–(P5), and the condition $\mathbb E\,q_t(\boldsymbol\beta_0) = 0$, not used in its proof, is removed from Proposition D.1. Literature assumptions (Rilstone et al. Assumptions A–C, consistency, Lahiri's conditions) are unchanged.
- **F10. Stationarity and ergodicity.** Bao and Ullah (2007) assume $\mathbb E\,\psi_T(\boldsymbol\beta_0) = 0$ at a unique $\boldsymbol\beta_0$ (eq. (1), p. 651), not stationarity or ergodicity; stationarity appears only in their examples. Section 7.1 of the full document now states this condition, with strict stationarity from $t = 0$ as a sufficient condition, not necessary and used only to verify the assumption in the simulation design; no proof uses stationarity. It is listed because a simulation started from arbitrary initial conditions can violate the assumption of Bao and Ullah: the auxiliary model is misspecified for the simulation model, so the solution of $\mathbb E\,s_T(\boldsymbol\beta) = 0$ depends on $T$ in general. The ergodicity item is removed: no result uses it, and consistency is assumed.
- **F11. Wording audit.** Every condition we add is now stated as a hypothesis of a proof, as sufficient, or as necessary and sufficient, and the two statements without proof (the behaviour of $B_{T,M}$ without hypothesis 3, and the rate $M^{-\varepsilon/(2+\varepsilon)}$ under moments of order $2 + \varepsilon$) are removed, since no result uses them. Changes in this note: T4 (seeds sufficient for independence across CoPs), B7 (hypotheses $\sqrt T(\hat{\boldsymbol\beta} - \boldsymbol\beta_0 - \delta_1) \to 0$ and $\mathbb E\,\delta_1 = 0$ made explicit), B8 (no-rate statement removed), DB2, F2, F3, F5, F6. Changes in the full document: Sections 1, 3 and 6 ("required", "must" replaced where the condition is sufficient), 5.6 and Proposition C.1 (unproved statements removed), 7.1 (the integrated-direction item stated as scope; the unproved alternative that $g$ does not depend on those parameters to first order removed), 7.4 (the necessary-and-sufficient statement made precise), 7.5 (items labelled), Section 8, Proposition B.1 (hypothesis weakened to what its proof uses), Appendix E (sufficient route labelled).
- **F12. Lean checks completed; DB2 condition corrected.** Lean now checks, in addition to F9: (P1) from summable autocovariances (stated as $|\operatorname{Cov}(X_s, X_t)| \le \gamma(|s - t|)$ with $\sum_k\gamma(k) < \infty$, without stationarity); the convergence $R_T(\hat{\boldsymbol\beta}) \to R$ in (P4) from Assumption C, consistency and (P1); hypothesis 2 of B8, the convergence of $\bar{\boldsymbol\beta}$, $\hat H$, $\hat R$, from (P3) and (P4); and the orders in the variance reduction of DB2. The DB2 ratio of Monte Carlo standard errors was stated as holding when the bootstrap second moments of both summands exist; orders in probability do not bound moments, so the condition is now $n_0^2\,\mathbb E^*[(4.4)^2]$ bounded and $n_0\,\mathbb E^*[(\nabla g'(L^*_b - \hat{\boldsymbol\beta}_d))^2]$ bounded away from zero. `precise_statements_B1_B3_B8.md` is updated to the properties of F9 and to the removals of F11.
- **F13. Remaining wording.** F6 (B1, B3) now records that its conditions were the ones stated at that point and that F9 replaced them. In the full document, Section 6 states the reduction of the Monte Carlo error by the control variate under the conditions of DB2, for OLS with a linear $g$.
- **F14. $\sqrt T$-consistency.** Bao and Ullah (2007, p. 652) assume $\sqrt T$-consistency of $\hat{\boldsymbol\beta}$ together with Assumptions A–C of Rilstone et al. (1996). I2 and Section 7.1 of the full document now state it as that literature assumption, and B3(a) takes it from I2. B9 (Proposition D.1) derives it from consistency, Assumptions A–C and $s_T(\boldsymbol\beta_0) = O_p(T^{-1/2})$ and serves only as a check; the convergence in (P4) is attributed to Assumption C, consistency and (P1), as in Lean (`P4_tendsto_of_P1`).
- **F15. Statement of B3(b) and the stationarity item.** B3(b) (Proposition A.1(b)) is now stated with $R_T(\boldsymbol\beta_0) \to R$ in probability in place of $R_T(\boldsymbol\beta_0) - R = O_p(T^{-1/2})$, which its proof uses only through an $o_p(T^{-1})$ remainder of (3.6). Section 7.1 of the full document and F10 now say that no proof uses stationarity and that it only verifies the assumption of Bao and Ullah in the simulation design.
- **F16. Conditions simplified without adding restrictions.** In Section 7.3 of the full document: (P2) is removed from the list, since only Proposition D.1, the check of $\sqrt T$-consistency, uses it, and D.1 now states it directly; (P1) is weakened to $R_T(\boldsymbol\beta_0) \to R$ in probability, which is all that Proposition A.1(b) and the convergence of $R_T(\hat{\boldsymbol\beta})$ use, and Proposition A.1(a) states the rate $O_p(T^{-1/2})$ as its own hypothesis; (P3) is split into (P3a) and (P3b), and uniform integrability of $T\delta_1\delta_1'$ is dropped from (P3b) because it follows from (P3a); (P4) is reduced to uniform integrability of $R_T(\hat{\boldsymbol\beta})$, its convergence following from Assumption C, consistency and (P1); bounded second moments of $\sqrt T(\hat{\boldsymbol\beta} - \boldsymbol\beta_0)$ are dropped from (P5) because they follow from (P3a); the sufficient condition that $R_T(\hat{\boldsymbol\beta})$ is uniformly integrable is dropped because it coincides with (P4). In Section 7.4: the item that $\boldsymbol\beta_0$ is interior is removed, because (7.4a) and Assumption A already require neighbourhoods of $\boldsymbol\beta_0$; integrability of $\delta_2$ and $\delta_1'\nabla^2 g\,\delta_1$ is derived from (P3a) and (P3b) instead of assumed. The same changes are made in B1, B3(b) and B8 here. The Lean checks of these changes are listed in F19.
- **F17. Checks of literature assumptions removed.** B9 (Proposition D.1 of the full document), which derived $\sqrt T$-consistency from consistency, Assumptions A–C and $s_T(\boldsymbol\beta_0) = O_p(T^{-1/2})$, is removed together with its flags F5 and F7, because $\sqrt T$-consistency is assumed by Bao and Ullah (2007, p. 652). B1(a) now takes $\sqrt T$-consistency from I2. In the full document, Appendix D ($\sqrt T$-consistency) is removed, and the former Appendix E is now Appendix D, with equations (D.1)–(D.6) and conditions (D-a)–(D-e). Earlier flags that mention B9 refer to the removed item.
- **F18. Two further conditions removed.** The scope item of Section 7.1 of the full document (no integrated or cointegrated directions) is removed: it restricted the auxiliary model beyond Assumptions A–C, $\mathbb E\,s_T(\boldsymbol\beta_0) = 0$ and $\sqrt T$-consistency, under which the expansion I2 holds. The hypothesis $\delta_1 = O_p(T^{-1/2})$ is removed from B3(a), because Bao and Ullah (2007, eq. (2), p. 652) state that $a_{-1/2} = \delta_1$ is $O_P(T^{-1/2})$. The orders $H_T(\boldsymbol\beta_0) - H = O_p(T^{-1/2})$ and $R_T(\boldsymbol\beta_0) - R = O_p(T^{-1/2})$ stay as hypotheses: Bao and Ullah's derivation uses them, but they state only the orders of the terms of the expansion.
- **F19. Lean updated to F16–F18.** `lean_proofs/Bias/Consistency.lean`, the check of B9, is removed, and $\sqrt T$-consistency is a hypothesis. B3(a) takes $\sqrt T$-consistency in place of $\delta_1 = O_p(T^{-1/2})$, which is derived from it and (1.1) (`bounded_scaled_delta1`). B3(b) takes uniform integrability of $T\|\delta_1\|^2$ and derives that of the entries of $T\delta_1\delta_1'$ (`B3_exact_covariance_of_uniformlyIntegrable`). `P4_tendsto_of_P1` is stated with $R_T(\boldsymbol\beta_0) \to R$ in probability, and the rate $O_p(T^{-1/2})$ implies it (`P1_of_rate`). The second moments of $\sqrt T(\hat{\boldsymbol\beta} - \boldsymbol\beta_0)$ in B8 Step 2 are derived from (P3a) (`second_moment_of_P3a`, used by `sample_cov_rootM_Chat` and `sample_cov_rootM_Sigmahat`). The integrability of $\delta_2$ and $\delta_1'\nabla^2 g\,\delta_1$ in B1(c) is derived from (P3a) and (P3b) (`B1_exact_bias_of_P3`).

## References

Bao, Y. and Ullah, A. (2007). The second-order bias and mean squared error of estimators in time-series models. *Journal of Econometrics* 140(2), 650–669. doi:10.1016/j.jeconom.2006.07.007.

Künsch, H. R. (1989). The jackknife and the bootstrap for general stationary observations. *Annals of Statistics* 17(3), 1217–1241. doi:10.1214/aos/1176347265.

Lahiri, S. N. (2003). *Resampling Methods for Dependent Data*. Springer, New York. doi:10.1007/978-1-4757-3803-2.

Patton, A., Politis, D. N. and White, H. (2009). Correction to "Automatic block-length selection for the dependent bootstrap" by D. Politis and H. White. *Econometric Reviews* 28(4), 372–375. doi:10.1080/07474930802459016.

Politis, D. N. and White, H. (2004). Automatic block-length selection for the dependent bootstrap. *Econometric Reviews* 23(1), 53–70. doi:10.1081/ETC-120028836.

Rilstone, P., Srivastava, V. K. and Ullah, A. (1996). The second-order bias and mean squared error of nonlinear estimators. *Journal of Econometrics* 75(2), 369–395. doi:10.1016/0304-4076(96)89457-7.

Seri, R., Martinoli, M., Secchi, D. and Centorrino, S. (2021). Model calibration and validation via confidence sets. *Econometrics and Statistics* 20, 62–86.

Yokoyama, R. (1980). Moment bounds for stationary mixing sequences. *Zeitschrift für Wahrscheinlichkeitstheorie und verwandte Gebiete* 52(1), 45–57. doi:10.1007/BF00534186.
