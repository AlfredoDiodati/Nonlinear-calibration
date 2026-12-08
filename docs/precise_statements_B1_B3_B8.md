# Precise statements of B1, B3 and B8

B1, B3 and B8 of `new_theory_for_validation.md` are stated "in the approximate-moment sense": an order such as $O(T^{-3/2})$ refers to the expectation of terms of a stochastic expansion, not to a moment of the estimator (Bao and Ullah, 2007, footnote 1, p. 652). That sense has no definition that can be checked, and the quantities the method uses are exact moments: $b$ is the exact bias of $IR_k$, and the reference runs estimate exact covariances. This file restates each result as a theorem about one of three precise objects, so that every claim is either a stochastic order ($O_p$, $o_p$), an exact identity between expectations of expansion terms, or a statement about exact moments with an explicit integrability condition.

Equation numbers in brackets refer to `new_theory_for_validation.md`. Nothing here changes the method; the changes are to hypotheses and to the form of the error terms, listed at the end.

## 0. Setting

Everything is indexed by the sample length $T$ and lives on one probability space. Norms are any fixed norms on $\mathbb R^p$ and on matrices.

- $s_T$, $H_T$, $R_T$, $H$, $R$ are as in Section 0 of the note, with $\mathbb E\,s_T(\beta_0) = 0$ exactly for every $T$ (Section 7.1 of the full document; strict stationarity from $t = 0$ is sufficient).
- $\delta_1 = -H^{-1}s_T(\beta_0)$ and $\delta_2$ as in (1.3); $\Sigma_T = \mathbb E\,\delta_1\delta_1'$ and $v_T = R\circ\Sigma_T$.
- $\rho^\beta_T = \hat\beta - \beta_0 - \delta_1 - \delta_2$, the remainder of (1.1). Input I2 (Bao and Ullah, 2007, eqs. (2)–(3), p. 652, under Rilstone et al., 1996, Assumptions A–C, p. 374) is the statement $\rho^\beta_T = O_p(T^{-3/2})$.
- $U_T = \sqrt T(\hat\beta - \beta_0)$, $D_T = \sqrt T\delta_1$, $G_T = \sqrt T(H_T(\hat\beta) - H)$, $G^0_T = \sqrt T(H_T(\beta_0) - H)$.
- Moment condition $\mathrm{M}_r(X)$ for a sequence $X_T$: $\sup_T \mathbb E\|X_T\|^r < \infty$.
- A sequence $X_T$ is uniformly integrable if every $X_T$ is integrable and $\sup_T\mathbb E[|X_T|\,1\{|X_T| \ge K\}] \to 0$ as $K \to \infty$.
- The hypotheses below are the properties the proofs use, (P1), (P3a), (P3b), (P4) and (P5) of Section 7.3 of the full document and $T\,\mathbb E\rho_T \to 0$ of its Section 7.4. Moment conditions under which they hold are given after each statement as sufficient conditions.
- $g: \mathbb R^p \to \mathbb R$ is any fixed map of $\beta$ with the properties each statement lists; it need not give an impulse response. The statements hold for any statistic of interest $g(\hat\beta)$ ("Scope of $g$" in Section 0 of the note). The local-projection IRF is the case of a linear $g$.

The three kinds of statement:

- **Stochastic**: an $O_p$ or $o_p$ statement about random variables.
- **Expansion moment**: an exact identity between expectations of the terms $\delta_1$, $\delta_2$ and their products. This is the precise content of "approximate moment".
- **Exact moment**: a statement about $\mathbb E\,g(\hat\beta)$, $\operatorname{Cov}$ or $\operatorname{Var}$ of the estimator itself, which needs an integrability condition.

## B1′. Bias of the IRF

Let $g$ satisfy the cubic Taylor bound [7.4a] of the full document on a ball around $\beta_0$, $|g(\beta_0 + h) - g(\beta_0) - \nabla g'h - \tfrac12 h'\nabla^2 g\,h| \le L_g\|h\|^3$, with $\nabla g$, $\nabla^2 g$ its derivatives at $\beta_0$; three continuous derivatives near $\beta_0$ are sufficient. Define the remainder

$$\rho_T = g(\hat\beta) - g(\beta_0) - \nabla g'(\delta_1 + \delta_2) - \tfrac12\,\delta_1'\nabla^2 g\,\delta_1 \tag{B1.1}$$

and the expansion bias $\tilde b_T = \mathbb E\left[\nabla g'(\delta_1 + \delta_2) + \tfrac12\,\delta_1'\nabla^2 g\,\delta_1\right]$.

**(a) Stochastic.** If $\rho^\beta_T = O_p(T^{-3/2})$ and $\delta_1 = O_p(T^{-1/2})$, $\delta_2 = O_p(T^{-1})$, then $\rho_T = O_p(T^{-3/2})$.

**(b) Expansion moment.** If $\mathrm{M}_2(D_T)$ holds and $\mathbb E\,\delta_2$ exists, then, exactly,

$$\tilde b_T = \nabla g'\,\mathbb E\,\delta_2 + \tfrac12\operatorname{tr}\!\left(\nabla^2 g\,\Sigma_T\right) \tag{B1.2}$$

**(c) Exact moment.** If in addition $g(\hat\beta)$ is integrable and $T\,\mathbb E\rho_T \to 0$, then $b_T = \mathbb E\,g(\hat\beta) - g(\beta_0)$ satisfies

$$b_T = \nabla g'\,\mathbb E\,\delta_2 + \tfrac12\operatorname{tr}\!\left(\nabla^2 g\,\Sigma_T\right) + o\!\left(T^{-1}\right) \tag{B1.3}$$

The condition $T\,\mathbb E\rho_T \to 0$ is necessary and sufficient for (B1.3), since $b_T - \tilde b_T = \mathbb E\,\rho_T$. A sufficient condition is $T\,\mathbb E|\rho_T| \to 0$. If $\sup_T T^{3/2}\,\mathbb E|\rho_T| < \infty$, the error is $O(T^{-3/2})$.

*Proof sketch.* (a) The Taylor bound, using $\hat\beta - \beta_0 = O_p(T^{-1/2})$ ($\sqrt T$-consistency, assumed with I2) and $\delta_1'\nabla^2 g\,(\delta_2 + \rho^\beta_T) = O_p(T^{-3/2})$. (b) Linearity of expectation and $\mathbb E\,\delta_1 = -H^{-1}\mathbb E\,s_T(\beta_0) = 0$. (c) $b_T - \tilde b_T = \mathbb E\,\rho_T$, and $|\mathbb E\rho_T| \le \mathbb E|\rho_T|$.

*Sufficient condition for (c) in the OLS case.* For OLS, $s_T(\beta) = H_T\beta - c_T$ and, exactly,

$$\rho^\beta_T = -H_T^{-1}(H_T - H)\,H^{-1}(H_T - H)\,H^{-1}s_T(\beta_0) \tag{B1.4}$$

from $A^{-1} - B^{-1} + B^{-1}(A - B)B^{-1} = A^{-1}(A - B)B^{-1}(A - B)B^{-1}$. For a linear $g$, as for a local-projection IRF, $\rho_T = \nabla g'\rho^\beta_T$, and Hölder's inequality with exponents $(3, 3, 3)$ gives $\sup_T T^{3/2}\mathbb E|\rho_T| < \infty$ when $\mathrm{M}_3(H_T^{-1})$, $\mathrm{M}_6(G^0_T)$ and $\mathrm{M}_3(\sqrt T s_T(\beta_0))$ hold. The condition on $H_T^{-1}$, finite inverse moments of $X'X/T$, is the substantive one: it fails when the regressor matrix can be close to singular with non-negligible probability.

*Change from the note.* The note's claim that the omitted terms are $O(T^{-3/2})$ "in the approximate-moment sense" is replaced by (c), which is about the exact bias $b$ the method subtracts, under the explicit condition $T\,\mathbb E\rho_T \to 0$. Nothing downstream uses the sharper approximate-moment order.

## B3′. Hessian at the estimate

Let $C_T$ be the exact covariance of (3.3), $C_{T,a} = \sum_c\operatorname{Cov}(H_T(\hat\beta)_{ac}, \hat\beta_c)$, and $\tilde C_T$ its expansion counterpart,

$$\tilde C_{T,a} = \sum_c\mathbb E\left[(H_T(\beta_0) - H)_{ac}\,\delta_{1,c}\right] + v_{T,a} \tag{B3.1}$$

**(a) Stochastic.** Under Rilstone et al. Assumption C, $\hat\beta - \beta_0 = O_p(T^{-1/2})$ ($\sqrt T$-consistency, assumed with I2), $\delta_2 = O_p(T^{-1})$ and $\rho^\beta_T = O_p(T^{-3/2})$ (I2), $R_T(\beta_0) - R = O_p(T^{-1/2})$ and $H_T(\beta_0) - H = O_p(T^{-1/2})$, equation (3.6) holds with an $O_p(T^{-3/2})$ remainder. This is Steps 1–3 of B3 in the note, which are already stochastic statements. The order $\delta_1 = O_p(T^{-1/2})$ follows from the first three. The order of $H_T(\beta_0) - H$ is needed for the cross terms of Step 3 (for example $(H_T(\beta_0) - H)_{ac}$ times the $O_p(T^{-1})$ part of $(\hat\beta - \beta_0)_c$); it follows from $\mathrm M_2(G^0_T)$ by Chebyshev. With property (P1), $R_T(\beta_0) \to R$ in probability, in place of the rate, the remainder is $o_p(T^{-1})$, which is all (b) uses. The rate, and so (P1), holds if the autocovariances of the entries of $\nabla^2 q_t(\beta_0)$ are summable, by Chebyshev's inequality.

**(b) Exact moment.** If $T$ times the remainder of (a) tends to zero in probability, $\|D_T\|^2$ is uniformly integrable over $T$ (property (P3a)), the entries of $T(H_T(\hat\beta) - H)(\hat\beta - \beta_0)'$ and $T(H_T(\beta_0) - H)\delta_1'$ are uniformly integrable over $T$ and $\sup_T\mathbb E\|G_T\| < \infty$ (property (P3b)), and $\sqrt T(\mathbb E\hat\beta - \beta_0) \to 0$ (B7), then

$$T\left(C_T - \tilde C_T\right) \to 0 \tag{B3.2}$$

The entries of $T\delta_1\delta_1'$ are then uniformly integrable, being bounded by $\|D_T\|^2$. A sufficient condition for (P3a) and (P3b) is $\mathrm{M}_{2+\varepsilon}$ for $U_T$, $D_T$, $G_T$ and $G^0_T$, for some $\varepsilon > 0$: by Hölder's inequality each product is bounded in $L^{1 + \varepsilon/2}$ uniformly in $T$, which gives uniform integrability.

*Proof sketch.* By (a), $T(H_T(\hat\beta) - H)_{ac}(\hat\beta - \beta_0)_c$ minus $T$ times the two leading terms of (3.6) tends to zero in probability. Both are uniformly integrable, so by Vitali's theorem their expectations differ by $o(1)$. The covariance differs from the cross moment by $T(\mathbb E H_T(\hat\beta) - H)(\mathbb E\hat\beta - \beta_0)$, at most $\mathbb E\|G_T\|\cdot\sqrt T\|\mathbb E\hat\beta - \beta_0\| = O(1)\cdot o(1)$.

*Change from the note.* (3.4) is stated with $O(T^{-3/2})$ in the approximate-moment sense, and Step 4 of the note's proof bounds mean shifts as approximate moments. (B3.2) replaces it with an exact statement of order $o(T^{-1})$, which is what B4 and B8 use. This is the content of B8 Step 1 in the note, moved to where it belongs.

## B4′. Bias formula with exact moments

Combining B1′(c), B3′(b), the identities B2 and B4 (proved in Lean) and B7:

$$b_T = \nabla g'H^{-1}\left(\tfrac12 v_T - C_T\right) + \tfrac12\operatorname{tr}\!\left(\nabla^2 g\,\Sigma_T\right) + o\!\left(T^{-1}\right) \tag{B4.1}$$

with $C_T$ the exact covariance, and $\Sigma_T$ replaceable by $\operatorname{Var}(\hat\beta)$, and $v_T$ by $R\circ\operatorname{Var}(\hat\beta)$, without changing the error order. This is (3.8) with every moment on the right an exact moment of an observable quantity, which is what the reference runs estimate. It needs one more step than the existing Lean identities: $\mathbb E\,\delta_2 = -H^{-1}(C_T - v_T) - \tfrac12H^{-1}v_T + o(T^{-1})$, obtained by substituting (B3.2) into B4's linear identity.

## B8′. Accuracy of the plug-in estimator

For each $T$, the $M \ge 2$ reference runs give i.i.d. copies $(\hat\beta_m, H_T(\hat\beta_m), R_T(\hat\beta_m))$. The estimators are the sample means $\bar\beta$, $\hat H$, $\hat R$, the sample covariance $\hat\Sigma$ of the $\hat\beta_m$ and $\hat C_a = \sum_c\widehat{\operatorname{Cov}}(H_T(\hat\beta_m)_{ac}, \hat\beta_{m,c})$, both with divisor $M - 1$, and $\hat b = F(\bar\beta, \hat H, \hat R, \hat C, \hat\Sigma)$ with $F$ as in (3.10).

**Hypotheses.**

1. The hypotheses of B1′(c), B3′(b) and B7, $H$ invertible, and $\nabla g$, $\nabla^2 g$ continuous at $\beta_0$.
2. $\{R_T(\hat\beta)\}_T$ is uniformly integrable (property (P4)). With Assumption C, consistency of $\hat\beta$ and (P1) this gives $R_T(\hat\beta) - R \to 0$ in probability.
3. For the rate in $M$ (property (P5)): the second moments of the entries of $G_T$, and the variances of the entries of $T(\hat\beta - \beta_0)(\hat\beta - \beta_0)'$ and $T(H_T(\hat\beta) - H)(\hat\beta - \beta_0)'$, are bounded in $T$. $\mathrm{M}_4(U_T)$ and $\mathrm{M}_4(G_T)$ are sufficient, by the Cauchy–Schwarz inequality. The second moments of the entries of $U_T$, also used, are bounded by (P3a).

**Conclusion.** $T(\hat b - b_T) = A_{T,M} + B_{T,M}$, where

$$\sup_{M \ge 2} P\left(|A_{T,M}| > \eta\right) \to 0 \ \text{ as } T \to \infty, \text{ for every } \eta > 0 \tag{B8.1}$$

$$\sup_{T,\ M \ge 2} P\left(\sqrt M\,|B_{T,M}| > K\right) \to 0 \ \text{ as } K \to \infty \tag{B8.2}$$

That is, $\hat b - b_T = o_p(T^{-1}) + O_p(M^{-1/2}T^{-1})$, the first term uniformly in $M$ and the second uniformly in $T$.

*Proof sketch.* $\hat C$ and $\hat\Sigma$ are unbiased for $C_T$ and $\operatorname{Var}(\hat\beta)$, so $T(\hat C - C_T)$ and $T(\hat\Sigma - \operatorname{Var}\hat\beta)$ have mean zero and, under hypothesis 3, variance $O(M^{-1})$ uniformly in $T$; they make up $B_{T,M}$, multiplied by the coefficients of $F$ at the true values. Everything else goes into $A_{T,M}$:

- $b_T$ against $F$ at the true values: $o(T^{-1})$ by (B4.1).
- $\bar\beta - \beta_0$ and $\hat H - H$: $\mathbb E\|\hat H - H\| \le \mathbb E\|H_T(\hat\beta) - H\| = O(T^{-1/2})$ for every $M$, by the triangle inequality and $\sup_T\mathbb E\|G_T\| < \infty$ in (P3b), and likewise $\mathbb E\|\bar\beta - \beta_0\| \to 0$ from the uniform integrability of $\|U_T\|^2$ in (P3a). They multiply derivatives of $F$ of order $T^{-1}$.
- $\hat R - R$: $\mathbb E\|\hat R - R\| \le \mathbb E\|R_T(\hat\beta) - R\| \to 0$ for every $M$, by hypothesis 2 and Vitali; it multiplies a derivative of order $T^{-1}$.
- Cross terms: an $o_p(1)$ coefficient error times $T(\hat C - C_T) = O_p(M^{-1/2})$ is $o_p(1)$ uniformly in $M$.

*Changes from the note.*

- **Error form.** The note writes $o(T^{-1}) + O_p(M^{-1/2}T^{-1})$. The first term is random, because it contains the plug-in errors of $\bar\beta$, $\hat H$ and $\hat R$, so it is $o_p(T^{-1})$, and it holds uniformly in $M$. (B8.1) and (B8.2) say how each term is uniform.
- **Rate in $M$.** The rate $M^{-1/2}$ for $\hat C$ and $\hat\Sigma$ needs bounded variances of $T(H_T(\hat\beta) - H)(\hat\beta - \beta_0)'$ and $T(\hat\beta - \beta_0)(\hat\beta - \beta_0)'$ uniformly in $T$, which is hypothesis 3.
- **Monte Carlo error of $\hat R$.** The note gives it as $O_p(M^{-1/2})$, which would need $\mathrm{M}_2(R_T(\hat\beta))$. It is not needed: $\hat R$ enters through a derivative of order $T^{-1}$, so $\hat R - R = o_p(1)$ uniformly in $M$ suffices, and that follows from uniform integrability alone.

## Summary of changes to the note

- B1: the approximate-moment claim is replaced by (B1.3) about the exact bias, under $T\,\mathbb E\rho_T \to 0$, with $T\,\mathbb E|\rho_T| \to 0$ sufficient; for OLS with linear $g$ a sufficient condition for the latter is $\mathrm{M}_3(H_T^{-1})$, $\mathrm{M}_6(G^0_T)$, $\mathrm{M}_3(\sqrt T s_T(\beta_0))$.
- B3: (3.4) is replaced by the exact statement (B3.2), $T(C_T - \tilde C_T) \to 0$, under (P3a) and (P3b), with moments of order $2 + \varepsilon$ sufficient.
- B4: (3.8) holds with exact moments, (B4.1).
- B8: the error is $o_p(T^{-1})$ uniformly in $M$ plus $O_p(M^{-1/2}T^{-1})$ uniformly in $T$; the $M^{-1/2}$ rate needs (P5), with fourth moments of $\sqrt T(\hat\beta - \beta_0)$ and $\sqrt T(H_T(\hat\beta) - H)$ sufficient; the $L^2$ condition on $R_T(\hat\beta)$ is not needed.

## Checked in Lean

Every statement above is proved in `lean_proofs/` (list of theorem names in `lean_proofs/README.md`), each in two forms: with the property as hypothesis (`B1_exact_bias_of_mean_remainder`, `B1_exact_bias_of_P3`, `B3_expansion_remainder_of_tendsto`, `B3_exact_covariance_of_uniformlyIntegrable`, `sample_cov_rootM_of_second_moments`, `sample_cov_rootM_Chat`, `sample_cov_rootM_Sigmahat`) and with the sufficient condition (`B1_exact_bias`, `B3_expansion_remainder`, `B3_exact_covariance`, `sample_cov_rootM`). The steps from the sufficient conditions to (P1), from (P1) and (P4) to the convergence of $R_T(\hat\beta)$, and from (P3a), (P3b) and (P4) to the convergence of $\bar\beta$, $\hat H$, $\hat R$ and the second moments of $U_T$ in B8′, are in `lean_proofs/Bias/SufficientConditions.lean`. Uniform integrability is defined as in Section 0 and proved equivalent to Mathlib's `UniformIntegrable` with $p = 1$. The Lean statements differ from the text in four places, none of which changes the content:

- **B3′(a), B3′(b).** They are stated for the vector $\sum_c (H_T(\hat\beta) - H)_{ac}(\hat\beta - \beta_0)_c$, the form in which (3.6) enters $C_a$, and the exact covariance is written as $\mathbb E[(H_T(\hat\beta) - H)(\hat\beta - \mathbb E\hat\beta)]$, whose coordinate $a$ is $C_{T,a}$. Uniform integrability in (b) is assumed for $\|D_T\|^2$ and for the coordinates of the two vectors, each a finite sum of the entries named in the text.
- **B1′(c), OLS.** The moment bound is stated for $T \ge 1$.
- **B8′.** The decomposition is proved for any estimator of the form $\sum_k \phi_k(\hat\theta)\hat m_k$ with $\phi$ continuous at $\theta_0$; a separate theorem shows that (3.10) has this form. Hypothesis 3 is used as: runs pairwise independent, with equal means and covariances, and bounded variances of the coordinates of $\sqrt T(H_T(\hat\beta) - H)$ and $\sqrt T(\hat\beta - \beta_0)$ and of their centred products, those of $\sqrt T(\hat\beta - \beta_0)$ derived from (P3a); with bounded second moments this is equivalent to (P5), since $xy - c = (XY - \mathbb E XY) - \mu_X(Y - \mu_Y) - \mu_Y(X - \mu_X)$ for $x = X - \mu_X$, $y = Y - \mu_Y$.
- **(P1).** Summable autocovariances are stated as $|\operatorname{Cov}(X_s, X_t)| \le \gamma(|s - t|)$ with $\sum_k\gamma(k) < \infty$ for each entry $X_t$ of $\nabla^2 q_t(\beta_0)$, which does not require stationarity.

## References

Bao, Y. and Ullah, A. (2007). The second-order bias and mean squared error of estimators in time-series models. *Journal of Econometrics* 140(2), 650–669.

Rilstone, P., Srivastava, V. K. and Ullah, A. (1996). The second-order bias and mean squared error of nonlinear estimators. *Journal of Econometrics* 75(2), 369–395.
