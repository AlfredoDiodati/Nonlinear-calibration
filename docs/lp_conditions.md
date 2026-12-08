# Conditions of the bias results for the local projections

This document checks the conditions of the bias results (`new_theory_for_validation.md`, Section 3, and `bias_expansion_requirements.md`, Section 7) for the two local projections the code corrects: the linear projection and the state-dependent projection. It separates three kinds of condition:

- **proved**: true for these estimators whatever the data, proved below and in Lean (`lean_proofs/Bias/LocalProjection.lean` and the files it cites);
- **conditions on the simulated process**: properties of the series the ABM produces, which the estimator formulas cannot establish and which have to be checked for the ABM;
- **not covered**: places where the estimators as implemented fall outside the results.

## 1. What the code estimates

The estimators are those of `montecarlo/bias_expansion_files.h` and `applications/lp_system.h`. They differ from `canonical_forms.md` in three ways, and this document follows the code.

- **Series.** $y_t$ is GDP growth, energy-demand growth, the change in employment, inflation ($\Delta\,100\log$ price) and the interest rate (level), not the levels of `canonical_forms.md`. The ABM is run for 200 periods of burn-in and 187 stored periods; the first three are dropped for the moving average.
- **Weight.** The switching series is the 4-period moving average of $100\log$ GDP, with GDP the cumulated growth from 100. The state weight is $F_t = e^{-\gamma z_t}/(1 + e^{-\gamma z_t})$, $\gamma = 2$, with $z_t$ the **causal** HP cycle at $t$ standardised by the mean and standard deviation of the cycle over periods $1, \dots, t$ (et_al `lp/lp_nl_causal.h`), not the two-sided full-sample cycle of `canonical_forms.md`. $\lambda$ is estimated on each run's switching series in the code; here it is treated as a fixed hyperparameter.
- **Response map.** The response at horizon $h \ge 1$ is the first-lag coefficient block of the horizon-$(h-1)$ regression times the shock matrix $d$, and $d$ is held fixed at $\bar d$, the mean over the reference runs (et_al `docs/LP_BIAS_DOCUMENTATION.md`). The response is therefore a linear function $g$ of the coefficients, and the bias of $d$ is not corrected (Section 5).

Every horizon is a least squares regression, $p = 4$ lags, on the rows of the last horizon (common rows, the default). Both models have the form

$$s_T(\beta) = H_T\beta - c_T, \qquad H_T = \frac{X'X}{T}, \qquad c_T = \frac{X'y}{T} \tag{1.1}$$

with $X$ the regressor matrix: rows $x_t = (1, y_{t-1}', \dots, y_{t-p}')'$ for the linear model, and $x_t = (1, (1 - F_{t-1})y_{t-1}', \dots, F_{t-1}y_{t-1}', \dots)'$ for the state-dependent one.

## 2. Proved for both models

**2.1 Pseudo-true value.** Define $\beta_0 = H^{-1}\mathbb E\,c_T$ with $H = \mathbb E\,H_T$, which exists when $H$ is nonsingular (condition S1 below). Then $\mathbb E\,s_T(\beta_0) = H\beta_0 - \mathbb E\,c_T = 0$ exactly, for every $T$ and whatever the dependence of the data: the bias is measured from the least squares projection coefficient. If the regressors are not stationary, $\beta_0$ depends on $T$; this is harmless here because $T$ is the same for the data and every run.

**2.2 Assumption C and the second derivative.** $H_T$ does not depend on $\beta$, so $R_T = 0$, $v = 0$, Assumption C holds with $M_t = 0$, $R_T(\hat\beta)$ is uniformly integrable, and the autocovariances of $\nabla^2 q_t$ are zero. Lean: `ols_hessian_constant`, and B6 (`B6_ols_second_derivative_zero`).

**2.3 The response map.** With $d$ fixed, $g$ is linear, so $\nabla^2 g = 0$ and the bias formula is B6's $b = -\nabla g'H^{-1}C + o(T^{-1})$ (`B6_ols_bias`).

**2.4 The expansion (1.1) of the note, without Bao and Ullah.** If $H_T$ has a left inverse and $s_T(\hat\beta) = 0$, then

$$\hat\beta - \beta_0 = -H_T^{-1}s_T(\beta_0) \tag{2.1}$$

exactly (`ols_estimator_error`): $H_T(\hat\beta - \beta_0) = (H_T\hat\beta - c_T) - (H_T\beta_0 - c_T) = -s_T(\beta_0)$. With $\delta_1 = -H^{-1}s_T(\beta_0)$ and $\delta_2 = -H^{-1}(H_T - H)\delta_1$ as in (1.2)–(1.3),

$$\hat\beta - \beta_0 - \delta_1 - \delta_2 = -H_T^{-1}(H_T - H)\,H^{-1}(H_T - H)\,H^{-1}s_T(\beta_0) \tag{2.2}$$

exactly (`B1_ols_remainder`), from $A^{-1} - B^{-1} + B^{-1}(A - B)B^{-1} = A^{-1}(A - B)B^{-1}(A - B)B^{-1}$. Taking norms,

$$\sqrt T\|\delta_1\| \le \|H^{-1}\|\,\sqrt T\|s_T\|, \qquad T\|\delta_2\| \le \|H^{-1}\|^2\,\sqrt T\|H_T - H\|\,\sqrt T\|s_T\|,$$

$$T^{3/2}\|\hat\beta - \beta_0 - \delta_1 - \delta_2\| \le \|H_T^{-1}\|\,\|H^{-1}\|^2\left(\sqrt T\|H_T - H\|\right)^2\sqrt T\|s_T\|$$

so if $\|H_T^{-1}\|$, $\sqrt T\|H_T - H\|$ and $\sqrt T\|s_T(\beta_0)\|$ are $O_p(1)$, then $\delta_1 = O_p(T^{-1/2})$, $\delta_2 = O_p(T^{-1})$ and the remainder is $O_p(T^{-3/2})$ (`ols_expansion_orders`). These are the inputs of B1′(a) and B3′(a). By (2.1), $\sqrt T(\hat\beta - \beta_0) = O_p(1)$ under the same conditions, so for least squares the $\sqrt T$-consistency that I2 assumes is derived, and consistency need not be assumed.

**2.5 Moments of the estimator error.** By (2.1), $\sqrt T\|\hat\beta - \beta_0\| \le \|H_T^{-1}\|\,\sqrt T\|s_T(\beta_0)\|$, and $(xy)^q \le (x^{2q} + y^{2q})/2$ gives

$$\mathbb E\left(\sqrt T\|\hat\beta - \beta_0\|\right)^q \le \tfrac12\left(\mathbb E\|H_T^{-1}\|^{2q} + \mathbb E\left(\sqrt T\|s_T(\beta_0)\|\right)^{2q}\right) \tag{2.3}$$

(`ols_moment_reduction`). Since $H_T$ does not depend on $\beta$, $\sqrt T(H_T(\hat\beta) - H) = \sqrt T(H_T(\beta_0) - H)$, so the two moment conditions of Section 7.3 on these coincide.

**2.6 The remainder condition of B1(c).** With (2.2) and $g$ linear, $T^{3/2}\,\mathbb E|\rho_T| \le \|\nabla g\|\,\|H^{-1}\|^2(\mathbb E\|H_T^{-1}\|^3 + \mathbb E\|\sqrt T(H_T - H)\|^6 + \mathbb E\|\sqrt T s_T\|^3)/3$ (`B1_ols_remainder_moment`), so $T\,\mathbb E|\rho_T| \to 0$ when these three moments are bounded in $T$.

**2.7 The state-dependent regressors.** $0 \le F \le 1$, so $|(1 - F)a| \le |a|$ and $|Fa| \le |a|$ (`weight_split_le`): every state-dependent regressor is bounded in absolute value by a linear one, and every product of two by a product of two linear ones. Any moment bound on the linear regressors, on $x_tx_t'$ and on $x_t u_t$ therefore holds for the state-dependent ones.

## 3. Conditions on the simulated process

What Section 2 leaves are conditions on the process the ABM produces. They cannot be read off the estimator, and they are not checked by this document or by Lean. They are sufficient conditions: with Section 2 they give properties (P1)–(P5) of Section 7.3 of the full document and $T\,\mathbb E\rho_T \to 0$ of its Section 7.4, which are what the theorems use.

- **S1. Nonsingular second moments.** $H = \mathbb E\,X'X/T$ nonsingular: no regressor is an exact linear combination of the others in population.
- **S2. Inverse moments of the Gram matrix.** $\sup_T \mathbb E\|H_T^{-1}\|^r < \infty$: $r = 3$ for the remainder condition (2.6); $r = 2q$, $q = 2 + \varepsilon$, for the moment bounds of B3 and B7 through (2.3); $r = 8$ for the $M^{-1/2}$ rate of B8 through (2.3) with $q = 4$ (a Hölder split with other exponents trades this against higher moments of $s_T$). This is the condition most likely to fail: it requires that $X'X/T$ is not close to singular with non-negligible probability in a sample of 184 periods with 21 (linear) or 41 (state-dependent) regressors.
- **S3. Moment bounds for the normalised sums.** $\sup_T \mathbb E\|\sqrt T s_T(\beta_0)\|^r$ and $\sup_T \mathbb E\|\sqrt T(H_T - H)\|^r$ bounded, up to $r = 8$ for (2.3) with $q = 4$ and $r = 6$ for (2.6). Input I4 (Yokoyama, Theorem 1) gives them when the summands are strictly stationary and strongly mixing with $\sum_i (i + 1)^{r/2 - 1}\alpha(i)^{\delta/(r + \delta)} < \infty$ and have moments of order $r + \delta$; the summands $x_t u_t$ and $x_t x_t'$ are products of two entries of $y$, so this needs $\mathbb E|y_t|^{2(r + \delta)} < \infty$, that is moments of order above 16 for $r = 8$.
- **S4. Stationarity and mixing.** The fitted sample is strictly stationary and strongly mixing at the rate in S3. The 200-period burn-in approximates stationarity; whether the ABM after burn-in is stationary and mixing is a property of the model.

S1–S4 are the sufficient conditions of Sections 7.1–7.3 of the full document, rewritten for least squares. They are used for both models; for the state-dependent model S3 and S4 are not enough (Section 4).

## 4. Not covered

**4.1 Integrated regressors.** The bias code fits the series with inflation and the interest rate undifferenced (`lp_system_from_stored`). These two series are not I(1) in the simulated runs, so the excluded case of Section 7.1 of the full document does not arise, and their stationarity is part of S4. Were any regressor I(1), $X'X/T$ would not converge to a constant, $\sqrt T(H_T - H)$ would not be $O_p(1)$, the inputs of 2.4 would fail, and every response would be affected, since each response is the first-lag block times $d$.

**4.2 The causal weight is not a stationary mixing process.** In the state-dependent model, $F_{t-1}$ depends on the whole past of the switching series: the causal HP filter starts at period 1, and $z_t$ is standardised with the running mean and standard deviation of the cycle over periods $1, \dots, t$. So even if $y_t$ is stationary and mixing, the regressors $x_t$ are not stationary (their distribution changes with $t$ as the running moments settle, at rate $t^{-1/2}$) and depend on the infinite past. Input I4 requires strict stationarity and strong mixing of the summands, so it does not give S3 for this model. Section 2 still holds, since it needs no stationarity; what is missing is the moment bound for $\sqrt T s_T$ and $\sqrt T(H_T - H)$, which would need a moment inequality for non-stationary, near-epoch-dependent arrays. That has not been established here. A weight standardised with fixed constants or over a fixed window would make $x_t$ a function of finitely many past values of a stationary process, up to the exponentially forgetting start of the filter, and would bring the model back under I4. Whether the causal HP cycle of the switching series is stationary when log GDP is I(1) is also not verified here. The two-sided weight of `canonical_forms.md` depends on future values as well and is not covered either; with $\lambda$ estimated on the whole sample, as in the code, the same applies through $\hat\lambda$.

**4.3 The bias of $d$.** The theory's $b$ is the bias of the response. The code corrects the bias of the coefficients times $\bar d$. The response of a run is $\hat\beta\,\hat d$, so its bias is

$$\mathbb E[\hat\beta\hat d] - \beta_0 d_0 = (\mathbb E\hat\beta - \beta_0)\,\mathbb E\hat d + \beta_0(\mathbb E\hat d - d_0) + \operatorname{Cov}(\hat\beta, \hat d)$$

(the covariance taken entry by entry over the products), and only the first term is estimated, with $\bar d$ for $\mathbb E\hat d$. The theorems justify that term; the other two, of the same order $T^{-1}$ in general, are not corrected. et_al lists this as a known limitation.

## 5. Summary

- **Proved for both models:** the structural conditions (pseudo-true value, Assumption C, $R_T = 0$, linear $g$), the expansion (1.1) itself, which for least squares is an exact identity and no longer depends on Bao and Ullah, the reduction of the moment conditions to S2 and S3, and the transfer of moment bounds from the linear to the state-dependent regressors.
- **To check for the ABM:** S1–S4, in particular the inverse moments of $X'X/T$ (S2) and the moments of $y$ up to order above 16 (S3) for the $M^{-1/2}$ rate, or about 12 without it.
- **Not covered as implemented:** the state-dependent model's causal weight, which is not stationary and mixing (4.2), and the part of the response bias that comes from $d$ (4.3). The undifferenced inflation and interest rate are not a problem, since they are not I(1) (4.1).

The proofs of Section 2 are in `lean_proofs/Bias/LocalProjection.lean` (`ols_estimator_error`, `ols_hessian_constant`, `ols_expansion_orders`, `ols_moment_reduction`, `weight_split_le`) and in the files it builds on (`B1_ols_remainder`, `B1_ols_remainder_moment`, `B6_ols_bias`); like the rest of the project they compile with no unfinished proof and use only Lean's standard axioms.
