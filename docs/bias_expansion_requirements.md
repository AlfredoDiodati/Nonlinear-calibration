# Bias-corrected IRF matching in the Model Confidence Set

## 1. Setting

Let a simulation model generate time series of length $T$ given a parameter vector $\theta$. A finite set of configurations of parameters (CoPs) $\theta_1, \dots, \theta_{m_0}$ is given, indexed by $i \in \mathcal M_0 = \{1, \dots, m_0\}$. Each CoP can be simulated any number of times with independent seeds.

An auxiliary model with parameter $\boldsymbol\beta \in \mathbb R^p$ is estimated on the real data and on every simulated series. The estimate $\hat{\boldsymbol\beta}$ solves

$$s_T(\hat{\boldsymbol\beta}) = 0 \tag{1.1}$$

where $s_T(\boldsymbol\beta) = T^{-1}\sum_{t=1}^T q_t(\boldsymbol\beta)$ is the gradient of the estimation criterion (OLS normal equations or ML score) and $q_t$ its contribution at time $t$. The impulse response at horizon $h = 1, \dots, H$ is

$$IR(h) = g_h(\hat{\boldsymbol\beta}) \tag{1.2}$$

with $g_h$ a known map from $\mathbb R^p$ to $\mathbb R$. When several responses are matched, $h$ indexes response–horizon pairs.

Nothing in Sections 2 to 8 uses that $g_h$ gives an impulse response. The corrected losses, the bias formula and the bias estimator hold for any statistic of interest $g_h(\hat{\boldsymbol\beta})$ that meets the conditions of Section 7.4, and "IRF" can be read as "statistic of interest" throughout. The conditions are that $g_h$ is a fixed map of $\boldsymbol\beta$ alone, smooth near $\boldsymbol\beta_0$, and has an expansion remainder small enough in mean. A statistic that also depends on another estimated quantity is covered only once that quantity is part of $\boldsymbol\beta$. For a nonlinear $g_h$ the second-derivative term of (5.4) stays in the formula, and the least squares simplifications that assume a linear $g_h$ (Appendix D) do not apply.

The auxiliary models in scope are the linear local projection (LP) and the state-dependent local projection (NLP), estimated by least squares. In a local projection each horizon $h$ has its own regression, with its own parameter vector $\boldsymbol\beta_h \in \mathbb R^{p_h}$, its own estimating equation (1.1) and its own number of rows $T_h$. Everything in Sections 5 and 6 is then applied separately to each horizon's regression, with $p = p_h$, $T = T_h$, $s_T$, $H_T$, $R_T$ and $\boldsymbol\beta$ those of that regression, and $g_h$ a function of $\boldsymbol\beta_h$ only. The derivatives $q_t$, $\nabla q_t$, $\nabla^2 q_t$, $\nabla g_h$ and $\nabla^2 g_h$ are either available in closed form or computed by automatic differentiation. On every series, simulated or real, all horizon regressions use the same rows: with $w$ the number of lags plus the largest horizon plus one, a series of length $N$ gives $N - w + 1$ rows, one per window of $w$ consecutive observations, and $T_h = N - w + 1$ for every $h$. This makes the simulated and the data IRFs comparable, and the bootstrap of Section 6 is built on it: each resampled lag vector contains one row of every horizon regression. For a given CoP, the pseudo-true parameter $\boldsymbol\beta_0$ is the unique value with $\mathbb E\,s_T(\boldsymbol\beta_0) = 0$, and

$$IR^{true}(h) = g_h(\boldsymbol\beta_0) \tag{1.3}$$

$IR^d(h)$ denotes the IRF estimated on the real data. It is held fixed, so all results are conditional on the observed data, as in Seri et al. (2021). Its finite-sample bias is treated in Section 6; its zero-mean estimation noise is not. For run $k$ of CoP $i$, with $IR_{k,i}(h) = g_h(\hat{\boldsymbol\beta}_{k,i})$, the loss is

$$L_{k,i} = \frac1H\sum_{h=1}^H\left(IR_{k,i}(h) - IR^d(h)\right)^2 \tag{1.4}$$

The Model Confidence Set (MCS) of Seri et al. (2021, Sections 4.1–4.2) uses $n$ independent runs per CoP with per-run losses $D_{k,i}$, $k = 1, \dots, n$. With $D_i = \mathbb E\,D_{k,i}$ and $\mathcal M^* = \{j : D_j = \min_i D_i\}$, it tests equality of the $D_i$ within a set $\mathcal M$ by a Wald statistic built from the sample means $\bar D_{n,i}$ and sample variances $\hat\sigma_i^2$ of the per-run losses, removes the CoP with the largest $\bar D_{n,i}$ when the test rejects, and iterates. By their Theorem 2,

$$\lim_{n\to\infty} P\left(\mathcal M^* \subset \hat{\mathcal M}_{1-\alpha}\right) \ge 1 - \alpha \tag{1.5}$$

provided that (A1) the vectors $(D_{k,1}, \dots, D_{k,m_0})$ are i.i.d. across $k$, the $D_{k,i}$ are independent across $i$, and $\mathbb E\,D_{k,i}$ is finite, and (A5) $\operatorname{Var}(D_{k,i})$ is finite. Since $\hat\sigma_i^2$ is the sample variance of the per-run losses, A1 is ensured by letting no quantity estimated from several of the $n$ runs enter the loss of a single run; such a quantity would in general make the per-run losses dependent.

## 2. Nuisance terms and target

Fix a CoP and a horizon and drop $i$ and $h$. Here $IR_k = g(\hat{\boldsymbol\beta}_k)$ is the IRF implied by the parameters estimated on run $k$; it varies across runs because $\hat{\boldsymbol\beta}_k$ does, and $\mathbb E\,IR_k$ is its average over all runs of the CoP. Write

$$IR_k = IR^{true} + b + e_k \tag{2.1}$$

where $b = \mathbb E\,IR_k - IR^{true}$ is the finite-sample bias and $e_k$ has mean zero and variance $\sigma^2 = \operatorname{Var}(IR_k)$. Then

$$\mathbb E\left(IR_k - IR^d\right)^2 = \left(IR^{true} - IR^d\right)^2 + N \tag{2.2}$$

with

$$N = \sigma^2 + b^2 + 2b\left(IR^{true} - IR^d\right) \tag{2.3}$$

The data IRF has the same structure. With $IR^{true}_d$ the auxiliary-model IRF at the pseudo-true parameter of the data-generating process,

$$IR^d = IR^{true}_d + b_d + u_d \tag{2.4}$$

where $b_d$ is its finite-sample bias at the data length and $u_d$ has mean zero. Conditioning on the data fixes the realization of $IR^d$, but this realization is always centred at $IR^{true}_d + b_d$.

The term $\sigma^2$ in (2.3) is a nuisance in every case: it rewards or penalises CoPs for the noise of their estimated IRF. Whether the terms in $b$ are a nuisance depends on the treatment of $b_d$. Two targets are coherent:

$$T^{(1)}_i = \frac1H\sum_{h=1}^H\left(\mathbb E\,IR_{k,i}(h) - IR^d(h)\right)^2 \tag{2.5}$$

which keeps the finite-sample bias on both sides, and

$$T^{(2)}_i = \frac1H\sum_{h=1}^H\left(IR^{true}_i(h) - \left(IR^d(h) - b_d(h)\right)\right)^2 \tag{2.6}$$

which removes it from both sides. Removing $b$ from the simulations only gives $(IR^{true}_i - IR^d)^2$, the distance from a bias-free IRF to a quantity centred at $IR^{true}_d + b_d$, which matches neither.

If the simulated runs and the data have the same length and the data were generated by CoP $0$, as in the Monte Carlo study of Section 9, then $\mathbb E\,IR^d = \mathbb E\,IR_{k,0}$, the biases cancel exactly in (2.5), and both (2.5) and (2.6) are minimised at CoP $0$ on average over data draws, whereas the simulation-only correction is minimised wherever $IR^{true}_i$ is close to $IR^{true}_0 + b_0$. When the simulation model is misspecified for the data, as for the US data, $b_d$ differs from every $b_i$ and the cancellation in (2.5) is only approximate. (2.5) then compares model and data as each is estimated at length $T$; (2.6) compares bias-free IRFs. Their rankings can differ by terms of order $T^{-1}$.

## 3. Corrected losses

Using $\mathbb E\,IR_k = IR^{true} + b$, (2.3) can be written as

$$N = \sigma^2 - b^2 + 2b\left(\mathbb E\,IR_k - IR^d\right) \tag{3.1}$$

$\sigma^2$, $b$ and $\mathbb E\,IR_k$ are estimated, separately for each CoP, from $M$ additional runs (reference simulations) independent of the $n$ runs used in the MCS. Let $\overline{IR}(h)$ be the mean of their IRFs, $\hat b(h)$ the bias estimate of Section 5, and $c = M/(M+1)$.

For the target (2.5) only the variance term is removed:

$$L^{(1)}_k = \frac1H\sum_{h=1}^H\left[\left(IR_k(h) - IR^d(h)\right)^2 - c\left(IR_k(h) - \overline{IR}(h)\right)^2\right] \tag{3.2}$$

For the target (2.6) the data IRF is replaced by $IR^{d*}(h) = IR^d(h) - \hat b_d(h)$, with $\hat b_d$ from Section 6, and all of (3.1) is removed:

$$L^{(2)}_k = \frac1H\sum_{h=1}^H\left[\left(IR_k(h) - IR^{d*}(h)\right)^2 - c\left(IR_k(h) - \overline{IR}(h)\right)^2 + \hat b(h)^2 - 2\hat b(h)\left(IR_k(h) - IR^{d*}(h)\right)\right] \tag{3.3}$$

The second term in both estimates $\sigma^2$ (Section 4). In the last term of (3.3), $\mathbb E\,IR_k$ is replaced by the run's own $IR_k$, which is unbiased for it. If $\hat b = b$ and $\hat b_d = b_d$, then $\mathbb E\,L^{(1)}_k$ and $\mathbb E\,L^{(2)}_k$ equal (2.5) and (2.6) respectively, up to the gap (4.2). Setting $\hat b_d = 0$ in (3.3) gives the simulation-only correction, which is not coherent (Section 2) and is used only as a comparison in Section 9.

Given the reference simulations and the data, $\overline{IR}(h)$, $\hat b(h)$ and $\hat b_d(h)$ are constants, so each loss depends on run $k$ only. The losses are therefore i.i.d. across $k$ conditional on the reference simulations and the data, A1 holds conditionally, and the sample variance of the per-run losses is the one required by the test. Any quantity estimated from the $n$ MCS runs themselves, such as their mean, would be shared by all rows and would in general break A1.

The MCS is valid for the conditional mean of the loss given the reference simulations and the data. The gap between that mean and the target is not covered by its confidence level. For (3.2) it is the variance-term gap (4.2). For (3.3) it contains in addition, at each horizon,

$$\hat b^2 - b^2 - 2\left(\hat b - b\right)\left(\mathbb E\,IR_k - IR^{d*}\right) \tag{3.4}$$

whose leading part is of order $M^{-1/2}T^{-1}\,|\mathbb E\,IR_k - IR^{d*}|$ by (5.11), and whose unconditional mean, when $\mathbb E\,\hat b = b$ and $\hat b$ is independent of $IR^{d*}$ (true because the reference simulations are independent of the data), is $\operatorname{Var}(\hat b)$, of order $M^{-1}T^{-2}$. The error of $\hat b_d$ is common to all CoPs and enters the loss differential between CoPs $i$ and $k$ through

$$2\left(\hat b_d - b_d\right)\left(IR^{true}_i - IR^{true}_k\right) \tag{3.5}$$

All runs of a CoP have the same length and, by (2.1), the same mean $IR^{true} + b$, so $b$ is not identified from replications alone. Section 5 identifies it through the second-order expansion of the estimator.

## 4. Variance term

The reference mean $\overline{IR}$ is independent of $IR_k$, has the same mean, and has variance $\sigma^2/M$. Hence

$$\mathbb E\left(IR_k - \overline{IR}\right)^2 = \frac{M+1}{M}\,\sigma^2 \tag{4.1}$$

and $c\,(IR_k - \overline{IR})^2$ with $c = M/(M+1)$ has expectation $\sigma^2$. Given the reference simulations, its conditional mean differs from $\sigma^2$ by

$$\frac{\sigma^2}{M+1} - c\left(\mathbb E\,IR_k - \overline{IR}\right)^2 \tag{4.2}$$

which has mean zero and standard deviation of order $\sigma^2/M$ (about $\sqrt2\,\sigma^2/M$ for Gaussian IRFs), because the reference noise enters only through the squared error of $\overline{IR}$. Subtracting instead the reference sample variance $\hat\sigma^2$ from every run would leave a gap $\sigma^2 - \hat\sigma^2$ of order $\sigma^2/\sqrt M$ (about $\sigma^2\sqrt{2/(M-1)}$ for Gaussian IRFs). With $M = 100$ the two are about $0.014\,\sigma^2$ and $0.14\,\sigma^2$. Without Gaussianity, with $\kappa$ the kurtosis of $IR_k$, the variance of $(\overline{IR} - \mathbb E\,IR_k)^2$ is $2\sigma^4/M^2 + (\kappa - 3)\sigma^4/M^3$, so the first standard deviation is $\sqrt2\,\sigma^2/M$ to leading order for any finite fourth moment, while $\operatorname{Var}(\hat\sigma^2) = \mu_4/M - \sigma^4(M-3)/(M(M-1))$ exactly, with $\mu_4 = \kappa\sigma^4$, whose leading term $(\kappa - 1)\sigma^4/M$ grows with the kurtosis. The additional run-to-run variability of $(IR_k - \overline{IR})^2$ enters the sample variance of the per-run losses and is accounted for by the test.

## 5. Bias estimator

Fix a CoP and a horizon and write $g = g_h$. Index conventions: for $a, c, d = 1, \dots, p$,

$$H_T(\boldsymbol\beta)_{ac} = \frac{\partial s_{T,a}(\boldsymbol\beta)}{\partial\beta_c} \tag{5.0a}$$

$$R_T(\boldsymbol\beta)_{acd} = \frac{\partial^2 s_{T,a}(\boldsymbol\beta)}{\partial\beta_c\,\partial\beta_d} \tag{5.0b}$$

so the first index of $H_T$ and $R_T$ is the equation and the others are the parameters; $R_T$ is symmetric in $(c, d)$. $H = \mathbb E\,H_T(\boldsymbol\beta_0)$ and $R = \mathbb E\,R_T(\boldsymbol\beta_0)$. $\nabla g$ is the $p$-vector with entries $\partial g/\partial\beta_a$ and $\nabla^2 g$ the $p\times p$ matrix with entries $\partial^2 g/\partial\beta_a\partial\beta_c$. For an array $R$ and a $p \times p$ matrix $\Sigma$, $(R\circ\Sigma)_a = \sum_{c,d}R_{acd}\Sigma_{cd}$. The bias formula (5.9) is invariant to multiplying $s_T$ by a nonzero constant, including a change of sign, because $H$, $R$ and $C$ are multiplied by the same constant; any scaling of the criterion can therefore be used, provided $s_T$, $H_T$ and $R_T$ are derived from the same one. In the notation of Bao and Ullah (2007): $s_T = \psi_T$, $H_T = H_1$, $H = \overline{H_1}$, $R_T = H_2$, $R = \overline{H_2}$, $Q = H^{-1}$, $V = H_T - H$.

### 5.1 Expansion of the estimator

By Bao and Ullah (2007, eqs. (2)–(4)), which extend Rilstone et al. (1996, eq. (3.1)) to dependent observations,

$$\hat{\boldsymbol\beta} - \boldsymbol\beta_0 = \delta_1 + \delta_2 + O_p\!\left(T^{-3/2}\right) \tag{5.1}$$

$$\delta_1 = -H^{-1}s_T(\boldsymbol\beta_0) \tag{5.2}$$

$$\delta_2 = -H^{-1}\left(H_T(\boldsymbol\beta_0) - H\right)\delta_1 - \tfrac12 H^{-1}R\left[\delta_1\otimes\delta_1\right] \tag{5.3}$$

Since $\mathbb E\,s_T(\boldsymbol\beta_0) = 0$, $\mathbb E\,\delta_1 = 0$ and the bias of $\hat{\boldsymbol\beta}$ to order $T^{-1}$ is $\mathbb E\,\delta_2$.

For the local projections, which are least squares, (5.1) does not rest on Bao and Ullah (2007). With $s_T(\boldsymbol\beta) = H_T\boldsymbol\beta - c_T$ the remainder of (5.1) is exactly $-H_T^{-1}(H_T - H)H^{-1}(H_T - H)H^{-1}s_T(\boldsymbol\beta_0)$ (Appendix D), and (5.1)–(5.3) with their orders follow directly when $\|H_T^{-1}\|$, $\sqrt T\|H_T - H\|$ and $\sqrt T\|s_T(\boldsymbol\beta_0)\|$ are $O_p(1)$ (checked in Lean, `ols_expansion_orders`; `docs/lp_conditions.md`, 2.4). Bao and Ullah's result is needed only for estimators other than least squares.

### 5.2 Bias of the IRF

Let $\Sigma = \mathbb E\,\delta_1\delta_1'$, with the derivatives of $g$ evaluated at $\boldsymbol\beta_0$, and let

$$\rho_T = g(\hat{\boldsymbol\beta}) - g(\boldsymbol\beta_0) - \nabla g'(\delta_1 + \delta_2) - \tfrac12\,\delta_1'\nabla^2 g\,\delta_1 \tag{5.4a}$$

be the remainder of the second-order expansion. A Taylor expansion of $g$ around $\boldsymbol\beta_0$ together with (5.1) gives $\rho_T = O_p(T^{-3/2})$ under the bound (7.4a) of Section 7.4. If moreover $g(\hat{\boldsymbol\beta})$ is integrable and $T\,\mathbb E\rho_T \to 0$ (Section 7.4 and Section 8), the exact bias $b = \mathbb E\,g(\hat{\boldsymbol\beta}) - g(\boldsymbol\beta_0)$ satisfies

$$b = \nabla g'\,\mathbb E\,\delta_2 + \tfrac12\operatorname{tr}\!\left(\nabla^2 g\,\Sigma\right) + o\!\left(T^{-1}\right) \tag{5.4}$$

because $\mathbb E\,\delta_1 = 0$ and $b$ minus the first two terms is $\mathbb E\,\rho_T$.

### 5.3 Second-order term

The expectation of the second term of (5.3) is $-\tfrac12 H^{-1}v$ with

$$v = R\circ\Sigma \tag{5.5}$$

The first term involves $\mathbb E[(H_T(\boldsymbol\beta_0) - H)\,\delta_1]$, which cannot be computed because $\boldsymbol\beta_0$ is unknown.

### 5.4 Hessian evaluated at the estimate

Define

$$C_a = \sum_c \operatorname{Cov}\!\left(H_T(\hat{\boldsymbol\beta})_{ac},\ \hat\beta_c\right) \tag{5.6}$$

the exact covariance that the reference runs estimate. Proposition A.1 shows that

$$\mathbb E\left[(H_T(\boldsymbol\beta_0) - H)\,\delta_1\right] = C - v + o\!\left(T^{-1}\right) \tag{5.7}$$

The term $v$ arises because $H_T(\hat{\boldsymbol\beta})$ varies with $\hat{\boldsymbol\beta}$ through $R$. Rilstone et al. (1996, p. 376) note that sample analogues of the bias evaluated at the estimate must be interpreted with care; (5.7) gives the required correction.

### 5.5 Bias formula

From (5.3), (5.5) and (5.7),

$$\mathbb E\,\delta_2 = -H^{-1}C + \tfrac12 H^{-1}v + o\!\left(T^{-1}\right) \tag{5.8}$$

and, substituting into (5.4),

$$b = \nabla g'\,H^{-1}\left(\tfrac12 v - C\right) + \tfrac12\operatorname{tr}\!\left(\nabla^2 g\,\Sigma\right) + o\!\left(T^{-1}\right) \tag{5.9}$$

By Proposition B.1, $\Sigma$ may be replaced by $\operatorname{Var}(\hat{\boldsymbol\beta})$ in the trace and in $v = R\circ\Sigma$ without changing the error order, so every moment on the right of (5.9) is an exact moment of an observable quantity.

### 5.6 Estimation

For each CoP, each horizon regression and each reference simulation $m = 1, \dots, M$, compute $\hat{\boldsymbol\beta}_m$, $H_{T,m}(\hat{\boldsymbol\beta}_m)$ and $R_{T,m}(\hat{\boldsymbol\beta}_m)$ by (5.0a)–(5.0b). Then compute, with divisor $M - 1$ for all sample covariances:

1. $\bar{\boldsymbol\beta} = M^{-1}\sum_m\hat{\boldsymbol\beta}_m$.
2. $\hat\Sigma_{cd} = (M-1)^{-1}\sum_m(\hat\beta_{m,c} - \bar\beta_c)(\hat\beta_{m,d} - \bar\beta_d)$.
3. $\hat H = M^{-1}\sum_m H_{T,m}(\hat{\boldsymbol\beta}_m)$ and $\hat R = M^{-1}\sum_m R_{T,m}(\hat{\boldsymbol\beta}_m)$.
4. $\hat C_a = \sum_c (M-1)^{-1}\sum_m\left(H_{T,m}(\hat{\boldsymbol\beta}_m)_{ac} - \hat H_{ac}\right)\left(\hat\beta_{m,c} - \bar\beta_c\right)$.
5. $\hat v = \hat R\circ\hat\Sigma$.
6. $\nabla g$ and $\nabla^2 g$ evaluated at $\bar{\boldsymbol\beta}$.

$$\hat b = \nabla g'\,\hat H^{-1}\left(\tfrac12\hat v - \hat C\right) + \tfrac12\operatorname{tr}\!\left(\nabla^2 g\,\hat\Sigma\right) \tag{5.10}$$

For OLS, $s_T(\boldsymbol\beta) = T^{-1}\sum_t x_t(x_t'\boldsymbol\beta - y_t)$, so $H_T = T^{-1}\sum_t x_t x_t'$ does not depend on $\boldsymbol\beta$, $R_T = 0$ and $\hat v = 0$. If moreover $g$ is linear in $\boldsymbol\beta$, as when the response is a coefficient or a fixed linear combination of coefficients, then $\nabla^2 g = 0$ and (5.10) reduces to $\hat b = -\nabla g'\,\hat H^{-1}\hat C$.

The same reference simulations provide $\overline{IR}(h)$ in (3.2)–(3.3), computed as $M^{-1}\sum_m g_h(\hat{\boldsymbol\beta}_m)$. $M$ is fixed by the simulation design; Section 9 repeats the analysis with $M$ doubled to check that the reference sampling error is negligible.

By Proposition C.1, $T(\hat b - b) = A_{T,M} + B_{T,M}$ with

$$\sup_{M \ge 2} P\left(|A_{T,M}| > \eta\right) \xrightarrow[T \to \infty]{} 0 \ \ \forall \eta > 0, \qquad \sup_{T,\ M \ge 2} P\left(\sqrt M\,|B_{T,M}| > K\right) \xrightarrow[K \to \infty]{} 0 \tag{5.11}$$

that is, $\hat b - b = o_p(T^{-1}) + O_p(M^{-1/2}T^{-1})$, the first term uniformly in $M$ and the second uniformly in $T$. The second term is the Monte Carlo error of the reference simulations. It is of order $b/\sqrt M$, is not reflected in the MCS, and must be made small by the choice of $M$. The rate $M^{-1/2}$ is proved under property (P5) of Section 7.3, which fourth moments of $\sqrt T(\hat{\boldsymbol\beta} - \boldsymbol\beta_0)$ and $\sqrt T(H_T(\hat{\boldsymbol\beta}) - H)$ imply.

## 6. Bias of the data IRF

Only one data series of length $n_d$ is available, so $b_d$ cannot be estimated from replications. It is estimated by a block bootstrap of the data series, which resamples the data without introducing a generating model. A parametric bootstrap from the fitted auxiliary model, as in Kilian (1998), would estimate the bias under the auxiliary model, which is misspecified for the data, instead of under the data-generating process.

The estimate is computed as follows, separately for each horizon regression but with the same bootstrap samples for all horizons.

1. Lag vectors. Let $X_t$, $t = 1, \dots, n_d$, be the vector of observed variables at time $t$. Let $w$ be the largest number of consecutive observations used by one regression row of any horizon, i.e. the number of lags plus the largest horizon plus one. Form the lag vectors $Y_i = (X_i, \dots, X_{i+w-1})$, $i = 1, \dots, n_0$, with $n_0 = n_d - w + 1$. Each $Y_i$ contains one row of every horizon regression. Resampling lag vectors instead of single observations preserves the structure of the regression rows (Lahiri, 2003, Section 4.3, p. 81).
2. Data estimate. Compute $\hat{\boldsymbol\beta}_d$ for each horizon from the $n_0$ rows obtained from $Y_1, \dots, Y_{n_0}$, and set $IR^d(h) = g_h(\hat{\boldsymbol\beta}_d)$; this is the data IRF used in (3.2)–(3.3). Computing the estimate on exactly these rows makes the circular block bootstrap centred at it and gives the subtracted term in (6.2) mean zero (see below).
3. Bootstrap samples. For $b = 1, \dots, B$: wrap $Y_1, \dots, Y_{n_0}$ circularly ($Y_{n_0 + j} = Y_j$); draw $k = \lceil n_0/\ell\rceil$ starting indices independently and uniformly from $\{1, \dots, n_0\}$; concatenate the blocks $(Y_{I}, \dots, Y_{I+\ell-1})$ for each starting index $I$; keep the first $n_0$ lag vectors. Let $W_b$ be the $n_0\times n_0$ diagonal matrix whose $t$-th diagonal entry is the number of times $Y_t$ appears among the kept lag vectors. Build the rows of every horizon regression from the kept lag vectors and compute $\hat{\boldsymbol\beta}^*_b$ for each horizon.
4. Linear term. For each horizon and each draw, with $\hat H_d = n_0^{-1}\sum_{t=1}^{n_0}\nabla q_t(\hat{\boldsymbol\beta}_d)$ computed once on the data rows,

$$L^*_b = \hat{\boldsymbol\beta}_d - \hat H_d^{-1}\,\frac{1}{n_0}\sum_{t=1}^{n_0}W_{b,tt}\,q_t(\hat{\boldsymbol\beta}_d) \tag{6.1}$$

For OLS with design matrix $X$ and response $y$ built from the $n_0$ data rows, and residuals $u = y - X\hat{\boldsymbol\beta}_d$, this is $L^*_b = \hat{\boldsymbol\beta}_d + (X'X)^{-1}X'W_bu$, and $\hat{\boldsymbol\beta}^*_b$ solves $X'W_bX\,\hat{\boldsymbol\beta}^*_b = X'W_by$. The Cholesky factor of $X'X$ is computed once.
5. Estimate. For each horizon,

$$\hat b_d(h) = \frac1B\sum_{b=1}^B\left[g_h(\hat{\boldsymbol\beta}^*_b) - g_h(\hat{\boldsymbol\beta}_d) - \nabla g_h(\hat{\boldsymbol\beta}_d)'\left(L^*_b - \hat{\boldsymbol\beta}_d\right)\right] \tag{6.2}$$

For $g_h$ linear in $\boldsymbol\beta$ the summand is $g_h(\hat{\boldsymbol\beta}^*_b) - g_h(L^*_b)$.

The subtracted term has bootstrap mean exactly zero, for every $B$. In the circular block bootstrap each of the $n_0$ kept positions is filled by a lag vector drawn uniformly from the circle, so $\mathbb E^*[W_b] = I$, where $\mathbb E^*$ is the expectation over bootstrap draws given the data. Since $\hat{\boldsymbol\beta}_d$ solves the estimating equation on exactly these rows, $\sum_t q_t(\hat{\boldsymbol\beta}_d) = 0$, hence $\mathbb E^*[L^*_b] = \hat{\boldsymbol\beta}_d$. The bootstrap expectation of (6.2) is therefore

$$\mathbb E^*\!\left[\hat b_d(h)\right] = \mathbb E^*\!\left[g_h(\hat{\boldsymbol\beta}^*)\right] - g_h(\hat{\boldsymbol\beta}_d) \tag{6.3}$$

the block-bootstrap estimate of the bias. $L^*_b - \hat{\boldsymbol\beta}_d$ is the first-order term of $\hat{\boldsymbol\beta}^*_b - \hat{\boldsymbol\beta}_d$: it is of order $n_0^{-1/2}$, has mean zero and carries most of the variability of each draw, while the bias is in the remainder, of order $n_0^{-1}$. For OLS with a linear $g_h$, subtracting it reduces the ratio of Monte Carlo standard errors to order $n_0^{-1/2}$ if $n_0^2\,\mathbb E^*[(g_h(\hat{\boldsymbol\beta}^*_b) - g_h(L^*_b))^2]$ is bounded and $n_0\,\mathbb E^*[(\nabla g_h'(L^*_b - \hat{\boldsymbol\beta}_d))^2]$ is bounded away from zero (`new_theory_for_validation.md`, DB2); orders in probability alone do not give this, and the first condition can fail when $X'W_bX$ is near singular with non-negligible bootstrap probability. The mean-zero property is proved under two conditions: the bootstrap satisfies $\mathbb E^*[W_b] = I$, which holds for the circular and the stationary block bootstrap but not for the moving block bootstrap; and every bootstrap regression row is a data regression row, which holds when any regressor constructed from the data, such as a state weight, is computed once on the data and carried inside the lag vectors, not recomputed on each bootstrap sample.

The circular block bootstrap, like the stationary one, is also centred at $\hat{\boldsymbol\beta}_d$. For M-estimators, the bootstrap estimate must be centred at the value that solves the bootstrap analogue of the population moment condition; for the circular and the stationary block bootstrap applied to the lag vectors, this value is the original estimate $\hat{\boldsymbol\beta}_d$, whereas for the moving and the non-overlapping block bootstrap it differs and has to be computed separately (Lahiri, 2003, Section 4.3, eq. (4.21), p. 82). Centring the moving block bootstrap at $\hat{\boldsymbol\beta}_d$ introduces extra bias and gives an approximation worse than the normal one (Lahiri, 2003, pp. 170–171).

The number of bootstrap samples is $B = 500$, increased in steps of $500$ until, for every horizon and response, the Monte Carlo standard error $\hat r_h/\sqrt B$ is at most $0.01\,\hat s_h$, where $\hat r_h$ is the standard deviation over $b$ of the summand of (6.2) and $\hat s_h$ the standard deviation over $b$ of $g_h(\hat{\boldsymbol\beta}^*_b)$. The tolerance is absolute, in units of the bootstrap standard error of the IRF, so that responses with bias close to zero do not prevent the rule from stopping. This stopping rule is a design choice of this document, not taken from the cited papers.

Block-bootstrap estimates of variances are consistent for stationary, mixing data when $\ell \to \infty$ and $\ell/n_d \to 0$ (Künsch, 1989). For the block-bootstrap estimate of the bias (6.3) of a smooth function of means, Lahiri (2003, Theorems 5.1–5.2, pp. 121–122) gives, for the moving, non-overlapping, circular and stationary block bootstrap alike,

$$\operatorname{Bias}\left(\hat b_d\right) = n_d^{-1}\ell^{-1}A_1 + o\!\left(n_d^{-1}\ell^{-1}\right) \tag{6.4}$$

and $\operatorname{Var}(\hat b_d) = O(n_d^{-3}\ell)$, where $A_1$ is a constant depending on the process. Since $b_d$ is of order $n_d^{-1}$, the relative bias of $\hat b_d$ is of order $\ell^{-1}$ and its relative noise of order $(\ell/n_d)^{1/2}$; balancing the two gives $\ell \propto n_d^{1/3}$. For the US data, $n_d = 188$ and $\ell \approx 5$ to $6$, so both relative errors are of the order of 20%. The block-bootstrap estimate of the variance has bias and variance of the same orders (Lahiri, 2003, Theorem 5.1(b) and Theorem 5.2(b)), so evaluating the expansion of Section 5 with bootstrap moments in place of reference simulations is not more accurate than (6.3) to first order. (6.4) and the variance statement refer to the bootstrap expectation (6.3); the Monte Carlo error of (6.2) around it is controlled separately by the stopping rule above.

The block length $\ell$ is chosen with the rule of Politis and White (2004, Section 3.3, eq. (14)) for the circular block bootstrap, applied to scalar series as follows. For a scalar series $Z_1, \dots, Z_N$ with mean $\bar Z$:

1. $\hat R(k) = N^{-1}\sum_{t=1}^{N-|k|}(Z_t - \bar Z)(Z_{t+|k|} - \bar Z)$ and $\hat\rho(k) = \hat R(k)/\hat R(0)$.
2. $\hat q$ is the smallest positive integer such that $|\hat\rho(\hat q + j)| < 2\sqrt{\log_{10}N/N}$ for all $j = 1, \dots, K_N$, with $K_N = \max(5, \lceil\sqrt{\log_{10}N}\,\rceil)$ (Politis and White, 2004, footnote c, p. 59; they state $K_N = \max(5, \sqrt{\log N})$ with $\log$ to base 10, and $K_N$ must be an integer).
3. Bandwidth $\kappa = 2\hat q$ (Politis and White, 2004, p. 59), and flat-top lag window $\lambda(t) = 1$ for $|t| \le 1/2$, $\lambda(t) = 2(1 - |t|)$ for $1/2 < |t| \le 1$, $\lambda(t) = 0$ otherwise (p. 58).
4. $\hat G = \sum_{k=-\kappa}^{\kappa}\lambda(k/\kappa)\,|k|\,\hat R(k)$ and $\hat g(0) = \sum_{k=-\kappa}^{\kappa}\lambda(k/\kappa)\,\hat R(k)$ (p. 58, eq. (8)).
5. $\hat D_{CB} = \tfrac43\hat g(0)^2$ (eq. (13)).
6. $\hat\ell(Z) = \text{round}\left((2\hat G^2/\hat D_{CB})^{1/3}N^{1/3}\right)$ (eq. (14)), set to $1$ if it is smaller than $1$ and to $n_0$ if it is larger than $n_0$.

The correction of Patton, Politis and White (2009) changes only the variance constant of the stationary bootstrap, to $D_{SB} = 2g(0)^2$; the rule above for the circular bootstrap is unchanged.

The rule is derived for the variance of a scalar sample mean (Politis and White, 2004, Theorem 3.1, citing Lahiri, 1999). It gives the right order $n_d^{1/3}$ for (6.3), but not the optimal constant, which for the bias of a nonlinear statistic depends on the constants of (6.4). The following combination across series is a design choice of this document. For every horizon regression $h$ and every coefficient $a$ with $\partial g_h/\partial\beta_a \neq 0$ at $\hat{\boldsymbol\beta}_d$, apply the rule to the series $Z_t = q_{t,a}(\hat{\boldsymbol\beta}_d)$, $t = 1, \dots, n_0$, the $a$-th component of that regression's per-row gradient at the data estimate. Set $\ell$ to the median of the resulting values, rounded to the nearest integer (halves rounded up). Compute $\hat b_d$ with this $\ell$ for the corrected loss, and report $\hat b_d$ also for $\ell - 2, \dots, \ell + 2$, restricted to $[1, n_0]$, as a sensitivity check.

## 7. Assumptions

The following conditions are to be verified for each CoP.

### 7.1 Simulated process and estimator

- [ ] $\mathbb E\,s_T(\boldsymbol\beta_0) = 0$ for every $T$, at a unique $\boldsymbol\beta_0$ (Bao and Ullah, 2007, eq. (1), p. 651). Section 5 uses it through $\mathbb E\,\delta_1 = 0$. No proof uses stationarity. A sufficient condition for this assumption, not necessary and used only to verify it in the simulation design, is that the simulated process is strictly stationary from $t = 0$, i.e. initial conditions are drawn from the stationary distribution. It is listed because a simulation started from arbitrary initial conditions can violate the assumption of Bao and Ullah: the auxiliary model is misspecified for the simulation model, so the solution of $\mathbb E\,s_T(\boldsymbol\beta) = 0$ depends on $T$ in general.
- [ ] $\hat{\boldsymbol\beta}$ is $\sqrt T$-consistent, as assumed in Bao and Ullah (2007, p. 652) together with Assumptions A–C of Rilstone et al. (1996), who assume consistency (p. 374).

### 7.2 Assumptions A–C of Rilstone et al. (1996, p. 374), with $s \ge 2$

- [ ] A. $\nabla^j q_t(\boldsymbol\beta)$ exists in a neighbourhood of $\boldsymbol\beta_0$ for $j \le 2$, and $\mathbb E\|\nabla^j q_t(\boldsymbol\beta_0)\|^2 < \infty$ for $j = 0, 1, 2$. For OLS this includes $\mathbb E\|x_t\varepsilon_t\|^2 < \infty$ and $\mathbb E\|x_t\|^4 < \infty$.
- [ ] B. $(\nabla s_T(\boldsymbol\beta'))^{-1} = O_p(1)$ for $\boldsymbol\beta'$ in a neighbourhood of $\boldsymbol\beta_0$; in particular $H$ is nonsingular.
- [ ] C. $\|\nabla^2 q_t(\boldsymbol\beta') - \nabla^2 q_t(\boldsymbol\beta_0)\| \le \|\boldsymbol\beta' - \boldsymbol\beta_0\|\,M_t$ in a neighbourhood of $\boldsymbol\beta_0$, with $\mathbb E|M_t| \le C < \infty$.

### 7.3 Conditions for (5.7), (5.9) and (5.11)

The proofs of Propositions A.1(b), B.1 and C.1 use the following properties, in addition to Sections 7.1–7.2. They are sufficient for (5.7), (5.9) and (5.11); necessary conditions are not derived. Most are uniform-integrability properties: the expansion (5.1)–(5.3) holds in probability, while $b$, $C$ and $\operatorname{Var}(\hat{\boldsymbol\beta})$ are exact expectations, and convergence in probability gives convergence of expectations for a uniformly integrable sequence (Vitali's theorem).

- [ ] (P1) $R_T(\boldsymbol\beta_0) \to R$ in probability (Proposition A.1(b), and the convergence of $R_T(\hat{\boldsymbol\beta})$ in (P4)).
- [ ] (P3a) $T\|\delta_1\|^2$ and $T\|\hat{\boldsymbol\beta} - \boldsymbol\beta_0\|^2$ are uniformly integrable over $T$ (Propositions A.1(b), B.1 and C.1).
- [ ] (P3b) The entries of $T(H_T(\hat{\boldsymbol\beta}) - H)(\hat{\boldsymbol\beta} - \boldsymbol\beta_0)'$ and $T(H_T(\boldsymbol\beta_0) - H)\delta_1'$ are uniformly integrable over $T$, and $\sup_T\mathbb E\|\sqrt T(H_T(\hat{\boldsymbol\beta}) - H)\| < \infty$ (Propositions A.1(b) and C.1).
- [ ] (P4) $R_T(\hat{\boldsymbol\beta})$ is uniformly integrable over $T$ (Proposition C.1). With Assumption C, the consistency of $\hat{\boldsymbol\beta}$ and (P1), it gives $R_T(\hat{\boldsymbol\beta}) \to R$ in probability. For OLS it holds trivially, since $R_T = 0$.
- [ ] (P5) The second moments of the entries of $\sqrt T(H_T(\hat{\boldsymbol\beta}) - H)$, and the variances of the entries of $T(\hat{\boldsymbol\beta} - \boldsymbol\beta_0)(\hat{\boldsymbol\beta} - \boldsymbol\beta_0)'$ and $T(H_T(\hat{\boldsymbol\beta}) - H)(\hat{\boldsymbol\beta} - \boldsymbol\beta_0)'$, are bounded in $T$ (Proposition C.1, for the rate $M^{-1/2}$ in (5.11)).

Sufficient conditions for these properties, for some $\varepsilon > 0$:

- [ ] The autocovariances of $\nabla^2 q_t(\boldsymbol\beta_0)$ are summable. By Chebyshev's inequality this gives $R_T(\boldsymbol\beta_0) - R = O_p(T^{-1/2})$, which implies (P1) and is the rate used by Proposition A.1(a).
- [ ] $\sup_T \mathbb E\|\sqrt T s_T(\boldsymbol\beta_0)\|^{2+\varepsilon} < \infty$. By Yokoyama (1980, Theorem 1) with $r = 2+\varepsilon$, it holds if the process is strong mixing with coefficients $\alpha(i)$, the components of $q_t(\boldsymbol\beta_0)$ have finite moments of order $2+\varepsilon+\delta$ for some $\delta > 0$, and $\sum_{i\ge0}(i+1)^{\varepsilon/2}\alpha(i)^{\delta/(2+\varepsilon+\delta)} < \infty$.
- [ ] $\sup_T \mathbb E\|\sqrt T(\hat{\boldsymbol\beta} - \boldsymbol\beta_0)\|^{2+\varepsilon} < \infty$.
- [ ] $\sup_T \mathbb E\|\sqrt T(H_T(\hat{\boldsymbol\beta}) - H)\|^{2+\varepsilon} < \infty$.
- [ ] $\sup_T \mathbb E\|\sqrt T(H_T(\boldsymbol\beta_0) - H)\|^{2+\varepsilon} < \infty$. For OLS this is the previous bound, since $H_T$ does not depend on $\boldsymbol\beta$. With the three previous bounds, this gives (P3a) by the de la Vallée-Poussin criterion, since $\sqrt T\delta_1 = -H^{-1}\sqrt T s_T(\boldsymbol\beta_0)$, and (P3b) by Hölder's inequality, each product being bounded in $L^{1+\varepsilon/2}$ uniformly in $T$.
- [ ] $\sup_T \mathbb E\|\sqrt T(\hat{\boldsymbol\beta} - \boldsymbol\beta_0)\|^4 < \infty$ and $\sup_T \mathbb E\|\sqrt T(H_T(\hat{\boldsymbol\beta}) - H)\|^4 < \infty$. These give (P5) by the Cauchy–Schwarz inequality.

Lean checks Propositions A.1–C.1 with the properties as hypotheses and under the sufficient conditions (`lean_proofs/Bias/SufficientConditions.lean`); there the summable autocovariances are stated as $|\operatorname{Cov}(X_s, X_t)| \le \gamma(|s - t|)$ with $\sum_k\gamma(k) < \infty$ for each entry $X_t$ of $\nabla^2 q_t(\boldsymbol\beta_0)$, which does not require stationarity. The steps from that rate to (P1) (`P1_of_rate`) and from (P1) and (P4) to the convergence of $R_T(\hat{\boldsymbol\beta})$ (`P4_tendsto_of_P1`) are checked there as well.

### 7.4 The map $g$

- [ ] Each $g_h$ is a fixed map of $\boldsymbol\beta$ alone, the same for every run and every $T$. It does not depend on the data except through $\hat{\boldsymbol\beta}$. A quantity estimated outside (1.1), such as the shock matrix $d$ of the local projections, either is held fixed, which leaves its own contribution to the bias uncorrected, or is added to $\boldsymbol\beta$.
- [ ] On a ball around $\boldsymbol\beta_0$, each $g_h$ satisfies
$$\left|g_h(\boldsymbol\beta) - g_h(\boldsymbol\beta_0) - \nabla g_h'(\boldsymbol\beta - \boldsymbol\beta_0) - \tfrac12(\boldsymbol\beta - \boldsymbol\beta_0)'\nabla^2 g_h\,(\boldsymbol\beta - \boldsymbol\beta_0)\right| \le L_g\|\boldsymbol\beta - \boldsymbol\beta_0\|^3 \tag{7.4a}$$
for a constant $L_g$, with the derivatives at $\boldsymbol\beta_0$. This gives $\rho_T = O_p(T^{-3/2})$ in Section 5.2. A sufficient condition is that $g_h$ is three times continuously differentiable near $\boldsymbol\beta_0$, or twice differentiable with a Lipschitz second derivative. The bound fails at points where the map involves a singular matrix inversion, a Cholesky factor of a matrix that is not positive definite, or a change of sign or ordering convention.
- [ ] $g_h(\hat{\boldsymbol\beta})$ is integrable and the expansion remainder (5.4a) satisfies $T\,\mathbb E\rho_T \to 0$. Under (P3a) and (P3b) the expansion terms $\delta_2$ and $\delta_1'\nabla^2 g\,\delta_1$ are integrable, so $\mathbb E\rho_T$ exists if and only if $g_h(\hat{\boldsymbol\beta})$ is integrable, and (5.4) holds for the exact bias if and only if $T\,\mathbb E\rho_T \to 0$, because $b$ minus the first two terms of (5.4) is exactly $\mathbb E\,\rho_T$ (Section 8; checked in Lean, `B1_exact_bias_of_P3`). A sufficient condition is $T\,\mathbb E|\rho_T| \to 0$. For OLS with a linear $g$ a sufficient condition for the latter is that $\mathbb E\|H_T^{-1}\|^3$, $\mathbb E\|\sqrt T(H_T - H)\|^6$ and $\mathbb E\|\sqrt T s_T(\boldsymbol\beta_0)\|^3$ are bounded in $T$ (Appendix D). For a nonlinear $g$ the remainder also contains the Taylor remainder of $g$, and the condition has to be checked for that $g$.

### 7.5 MCS

The first, second and fifth items are sufficient conditions, not necessary ones, for A1 conditional on the reference simulations and the data (Section 3); the first also makes the reference simulations have the distribution of the MCS runs, which $\overline{IR}$ and $\hat b$ use. The third is a precision requirement, not a hypothesis of any result: by (5.11) the reference error in $\hat b$ is of order $M^{-1/2}T^{-1}$ and is not covered by the MCS.

- [ ] All runs of a CoP, MCS and reference, have the same $T$, initialization and burn-in, and independent seeds.
- [ ] $\overline{IR}$, $\hat b$ and all cross-run moments entering them are computed from the reference simulations only, and each per-run loss depends only on run $k$, on these quantities and on the data.
- [ ] $M$ is large enough for the reference sampling error to be negligible relative to the loss differences between CoPs.
- [ ] The per-run losses have finite variance (A5). A sufficient condition is that the simulated IRFs have finite fourth moments.
- [ ] CoPs are simulated independently, without common random numbers, and each CoP has its own reference simulations.

### 7.6 Data-side bias

- [ ] The data series is stationary and strong mixing, and $g \circ \hat{\boldsymbol\beta}$ is, or is well approximated by, a smooth function $H$ of sample means satisfying the conditions of Lahiri (2003, p. 121) used for (6.4): Condition $D_r$ with $r = 3$ ($H$ three times continuously differentiable, with third derivatives bounded by $C(1 + \|x\|^{a_0})$), and Condition $M_r$ with $r = 3 + a_0$ ($\mathbb E\|X_1\|^{2r+\delta} < \infty$ and $1 + \sum_{n\ge1} n^{2r-1}\alpha(n)^{\delta/(2r+\delta)} < \infty$ for some $\delta > 0$).
- [ ] The block length is chosen by the rule at the end of Section 6, which gives $\ell$ of order $n_d^{1/3}$; $\hat b_d$ is reported for $\ell - 2, \dots, \ell + 2$.
- [ ] The block bootstrap is applied to lag vectors, satisfies $\mathbb E^*[W_b] = I$ and is centred at $\hat{\boldsymbol\beta}_d$, and $\hat{\boldsymbol\beta}_d$ is computed on exactly the $n_0$ rows obtained from the lag vectors (Section 6, steps 1–2). The circular and the stationary block bootstrap satisfy both properties; the circular one is used because the block-length rule of Section 6 is derived for it.
- [ ] Regressors constructed from the data, such as state weights, are computed once on the data and carried inside the lag vectors, so that every bootstrap regression row is a data regression row and the subtracted term in (6.2) has mean zero.

## 8. Approximate and exact moments

The exact bias of $\hat{\boldsymbol\beta}$ is $\mathbb E(\hat{\boldsymbol\beta} - \boldsymbol\beta_0)$, which need not exist. The approximate bias is the expectation of the truncated expansion, $\mathbb E(\delta_1 + \delta_2)$, which exists under moment conditions on $q_t$ even when the exact bias does not (Bao and Ullah, 2007, footnote 1). The two coincide up to $o(T^{-1})$ if and only if the expectation of the remainder is $o(T^{-1})$; uniform integrability of $T$ times the remainder is a sufficient condition.

In (5.4)–(5.11), $b$, $C$ and $\operatorname{Var}(\hat{\boldsymbol\beta})$ are exact moments. The expansion enters only through stochastic orders ($O_p$) and through exact expectations of its terms, and the step from the expansion to the exact moments is made by explicit integrability conditions: $T\,\mathbb E\rho_T \to 0$ for (5.4) (Section 7.4), and the properties (P1)–(P5) of Section 7.3 for (5.7) and (5.11), used through Vitali's theorem. Under these conditions the correction removes the exact bias of the IRF to order $T^{-1}$. An earlier version stated (5.4)–(5.11) only in the approximate-moment sense; the changes are listed in item F6 of `new_theory_for_validation.md`, and Propositions A.1, B.1 and C.1 are checked in Lean (`lean_proofs/`).

The MCS is valid in any case: under A1 and A5, (1.5) holds for the CoPs that minimize the exact mean of the per-run loss. What depends on the conditions above is that, for (3.3), this exact mean is within $o(T^{-1})$ of the target (2.6). The loss (3.2) does not use $\hat b$ and is not affected. The condition $T\,\mathbb E\rho_T \to 0$ is the one that can fail in practice: with heavy-tailed estimators, for instance OLS with a regressor matrix that is near singular with non-negligible probability, the exact residual bias may exceed the uncorrected one. Appendix D gives sufficient conditions.

## 9. Monte Carlo design

In the Monte Carlo study the benchmark series is a run of length $T$ of a known CoP $0$, and recovery of CoP $0$ is one of the measures of performance. In each replication the analysis conditions on the benchmark draw, exactly as on the US data; recovery rates are frequencies over replications, i.e. over benchmark draws. Three experiments are compared.

(A) Loss (3.2). The biases are kept on both sides and cancel because the benchmark comes from CoP $0$. On the US data this cancellation is only approximate.

(B) Loss (3.3) with $\hat b_d = 0$: bias removed from the simulations only. Across replications the benchmark is centred at $IR^{true}_0 + b_0$, so CoPs with $IR^{true}_i$ close to $IR^{true}_0 + b_0$ are favoured. Comparing (B) with (A) measures the cost of correcting one side.

(C) Loss (3.3) with $\hat b_d$ from (6.2), computed on the single benchmark series, as it would be on the US data, without using replications of CoP $0$. Comparing (C) with (A) shows whether removing the bias from both sides improves recovery.

(A) is not a perfectly corrected version of (C). With the true biases, (C) ranks CoPs by $(IR^{true}_i + b_0 - IR^d)^2$ and (A) by $(IR^{true}_i + b_i - IR^d)^2$; the two coincide at CoP $0$ and differ elsewhere by $b_i - b_0$. A version of (C) with the true biases would require $IR^{true}_i$, which is not available without very long runs. Each experiment is repeated with $M$ doubled; a change in the results indicates that the reference sampling error is not negligible.

## References

Bao, Y. and Ullah, A. (2007). The second-order bias and mean squared error of estimators in time-series models. *Journal of Econometrics* 140(2), 650–669. doi:10.1016/j.jeconom.2006.07.007.

Doukhan, P. (1994). *Mixing: Properties and Examples*. Lecture Notes in Statistics 85. Springer, New York. doi:10.1007/978-1-4612-2642-0.

Kilian, L. (1998). Small-sample confidence intervals for impulse response functions. *Review of Economics and Statistics* 80(2), 218–230. doi:10.1162/003465398557465.

Künsch, H. R. (1989). The jackknife and the bootstrap for general stationary observations. *Annals of Statistics* 17(3), 1217–1241. doi:10.1214/aos/1176347265.

Lahiri, S. N. (2003). *Resampling Methods for Dependent Data*. Springer Series in Statistics. Springer, New York. doi:10.1007/978-1-4757-3803-2.

Patton, A., Politis, D. N. and White, H. (2009). Correction to "Automatic block-length selection for the dependent bootstrap" by D. Politis and H. White. *Econometric Reviews* 28(4), 372–375. doi:10.1080/07474930802459016.

Politis, D. N. and White, H. (2004). Automatic block-length selection for the dependent bootstrap. *Econometric Reviews* 23(1), 53–70. doi:10.1081/ETC-120028836.

Rilstone, P., Srivastava, V. K. and Ullah, A. (1996). The second-order bias and mean squared error of nonlinear estimators. *Journal of Econometrics* 75(2), 369–395. doi:10.1016/0304-4076(96)89457-7.

Rilstone, P. and Ullah, A. (2005). Corrigendum to "The second-order bias and mean squared error of nonlinear estimators". *Journal of Econometrics* 124(1), 203–204. doi:10.1016/j.jeconom.2004.01.001. (Corrects the mean squared error of Rilstone et al., 1996, Proposition 3.4; the bias result used here is unaffected.)

Seri, R., Martinoli, M., Secchi, D. and Centorrino, S. (2021). Model calibration and validation via confidence sets. *Econometrics and Statistics* 20, 62–86.

Yokoyama, R. (1980). Moment bounds for stationary mixing sequences. *Zeitschrift für Wahrscheinlichkeitstheorie und verwandte Gebiete* 52(1), 45–57. doi:10.1007/BF00534186.

---

## Appendix A. Proof of (5.7)

**Proposition A.1.** Let $\tilde C_a = \mathbb E\left[(H_T(\boldsymbol\beta_0) - H)\,\delta_1\right]_a + v_a$.

(a) Under Assumptions A–C, $\sqrt T$-consistency (Section 7.1), (5.1) and $R_T(\boldsymbol\beta_0) - R = O_p(T^{-1/2})$, (A.4) below holds with an $O_p(T^{-3/2})$ remainder.

(b) Under Assumptions A–C, $\sqrt T$-consistency, (5.1) and properties (P1), (P3a) and (P3b) of Section 7.3, if $\sqrt T(\mathbb E\hat{\boldsymbol\beta} - \boldsymbol\beta_0) \to 0$ (Proposition B.1), then the exact covariance (5.6) satisfies

$$T\left(C_a - \tilde C_a\right) \to 0 \tag{A.1}$$

which is (5.7).

*Proof.* Part (a) follows Rilstone et al. (1996, Lemma 3.1). By the mean value theorem and Assumption C,

$$H_T(\hat{\boldsymbol\beta})_{ac} = H_T(\boldsymbol\beta_0)_{ac} + \sum_d R_T(\boldsymbol\beta_0)_{acd}\,(\hat{\boldsymbol\beta} - \boldsymbol\beta_0)_d + r_{ac} \tag{A.2}$$

with $|r_{ac}| \le \|\hat{\boldsymbol\beta} - \boldsymbol\beta_0\|^2\,\bar M_T$ and $\bar M_T = T^{-1}\sum_t M_t = O_p(1)$, so $r = O_p(T^{-1})$. Since $\hat{\boldsymbol\beta} - \boldsymbol\beta_0 = \delta_1 + O_p(T^{-1})$ and $R_T(\boldsymbol\beta_0) - R = O_p(T^{-1/2})$,

$$\sum_d R_T(\boldsymbol\beta_0)_{acd}(\hat{\boldsymbol\beta} - \boldsymbol\beta_0)_d = \sum_d R_{acd}\,\delta_{1,d} + O_p\!\left(T^{-1}\right) \tag{A.3}$$

Hence $H_T(\hat{\boldsymbol\beta}) - H_T(\boldsymbol\beta_0) - R\,\delta_1 = O_p(T^{-1})$, and multiplying by $(\hat{\boldsymbol\beta} - \boldsymbol\beta_0)_c = \delta_{1,c} + O_p(T^{-1})$,

$$\left(H_T(\hat{\boldsymbol\beta})_{ac} - H_{ac}\right)(\hat{\boldsymbol\beta} - \boldsymbol\beta_0)_c = \left(H_T(\boldsymbol\beta_0)_{ac} - H_{ac}\right)\delta_{1,c} + \sum_d R_{acd}\,\delta_{1,d}\,\delta_{1,c} + O_p\!\left(T^{-3/2}\right) \tag{A.4}$$

For (b), the same steps with $R_T(\boldsymbol\beta_0) - R = o_p(1)$ give (A.3) with an $o_p(T^{-1/2})$ remainder and (A.4) with an $o_p(T^{-1})$ remainder. Sum (A.4) over $c$ and multiply by $T$. The two sides differ by a term that tends to zero in probability. Both sides are uniformly integrable by (P3a) and (P3b), the entries of $T\delta_1\delta_1'$ being bounded by $T\|\delta_1\|^2$, and by Vitali's convergence theorem their expectations differ by $o(1)$. The expectation of the right side is $T\tilde C_a$, the second term giving $\sum_{c,d}R_{acd}\Sigma_{cd} = v_a$. The expectation of the left side is $T\,\mathbb E[(H_T(\hat{\boldsymbol\beta}) - H)(\hat{\boldsymbol\beta} - \boldsymbol\beta_0)]_a$, which differs from $T C_a = T\,\mathbb E[(H_T(\hat{\boldsymbol\beta}) - H)(\hat{\boldsymbol\beta} - \mathbb E\hat{\boldsymbol\beta})]_a$ by at most $\mathbb E\|\sqrt T(H_T(\hat{\boldsymbol\beta}) - H)\|\cdot\sqrt T\|\mathbb E\hat{\boldsymbol\beta} - \boldsymbol\beta_0\| = O(1)\cdot o(1)$. $\square$

Both parts are checked in Lean: (a) in `B3_expansion_remainder`, and with (P1), giving the $o_p(T^{-1})$ remainder, in `B3_expansion_remainder_of_tendsto`, both with $\sqrt T$-consistency as hypothesis and the order of $\delta_1$ derived from it and (5.1); (b), given the $o_p(T^{-1})$ remainder, under (P3a) and (P3b) in `B3_exact_covariance_of_uniformlyIntegrable`, which derives the uniform integrability of the entries of $T\delta_1\delta_1'$ from (P3a), and under the sufficient conditions of Section 7.3 in `B3_exact_covariance`.

## Appendix B. Variance of the estimator

**Proposition B.1.** If $\sqrt T(\hat{\boldsymbol\beta} - \boldsymbol\beta_0 - \delta_1) \to 0$ in probability (implied by (5.1)), $\mathbb E\,\delta_1 = 0$ and $T\|\delta_1\|^2$, $T\|\hat{\boldsymbol\beta} - \boldsymbol\beta_0\|^2$ are uniformly integrable over $T$ (property (P3a) of Section 7.3), then

$$\operatorname{Var}(\hat{\boldsymbol\beta}) = \mathbb E\,\delta_1\delta_1' + o\!\left(T^{-1}\right) \tag{B.1}$$

*Proof.* By hypothesis,

$$\sqrt T\,(\hat{\boldsymbol\beta} - \boldsymbol\beta_0) - \sqrt T\,\delta_1 \xrightarrow{p} 0 \tag{B.2}$$

Under the sufficient conditions of Section 7.3, the uniform integrability of $\|\sqrt T\delta_1\|^2$ and $\|\sqrt T(\hat{\boldsymbol\beta} - \boldsymbol\beta_0)\|^2$ follows from the de la Vallée-Poussin criterion, since $\sqrt T\delta_1 = -H^{-1}\sqrt T s_T(\boldsymbol\beta_0)$. By (B.2) and Vitali's convergence theorem,

$$\mathbb E\left[(\hat{\boldsymbol\beta} - \boldsymbol\beta_0)(\hat{\boldsymbol\beta} - \boldsymbol\beta_0)'\right] = \mathbb E\,\delta_1\delta_1' + o\!\left(T^{-1}\right) \tag{B.3}$$

The same argument applied to first moments, with $\mathbb E\,\delta_1 = 0$, gives

$$\left(\mathbb E\hat{\boldsymbol\beta} - \boldsymbol\beta_0\right)\left(\mathbb E\hat{\boldsymbol\beta} - \boldsymbol\beta_0\right)' = o\!\left(T^{-1}\right) \tag{B.4}$$

and (B.1) follows from (B.3) and (B.4). $\square$

The proposition is checked in Lean with (P3a) as hypothesis (`B7_variance_of_uniformlyIntegrable`, `B7_mean_tendsto_zero_of_uniformlyIntegrable`) and under moments of order $2 + \varepsilon$ (`B7_variance`, `B7_mean_tendsto_zero`).

## Appendix C. Accuracy of the plug-in estimator

**Proposition C.1.** Under (5.9), Proposition B.1 and properties (P1), (P3a), (P3b), (P4) and (P5) of Section 7.3, with independent reference runs, $H$ invertible and $\nabla g$, $\nabla^2 g$ continuous at $\boldsymbol\beta_0$, (5.11) holds.

*Proof.* Write

$$F(\boldsymbol\beta, H, R, C, \Sigma) = \nabla g(\boldsymbol\beta)'H^{-1}\left(\tfrac12 R\circ\Sigma - C\right) + \tfrac12\operatorname{tr}\!\left(\nabla^2 g(\boldsymbol\beta)\,\Sigma\right) \tag{C.1}$$

so that $\hat b = F(\bar{\boldsymbol\beta}, \hat H, \hat R, \hat C, \hat\Sigma)$, and by (5.9) and Proposition B.1, $T(F(\boldsymbol\beta_0, H, R, C, \operatorname{Var}\hat{\boldsymbol\beta}) - b) \to 0$.

$F$ is linear in the moments $m = (C, \Sigma)$: $F = \sum_k\phi_k(\boldsymbol\beta, H, R)\,m_k$, where the coefficients are $-w_a$ for $C_a$ and $\tfrac12\sum_a w_a R_{acd} + \tfrac12(\nabla^2 g)_{dc}$ for $\Sigma_{cd}$, with $w = H^{-1\prime}\nabla g(\boldsymbol\beta)$. They are continuous at $(\boldsymbol\beta_0, H, R)$ because $H$ is invertible and $\nabla g$, $\nabla^2 g$ are continuous. Hence

$$T(\hat b - b) = \underbrace{\sum_k\phi_k(\boldsymbol\beta_0, H, R)\,T(\hat m_k - m_k)}_{B_{T,M}} + \sum_k\left[\phi_k(\bar{\boldsymbol\beta}, \hat H, \hat R) - \phi_k(\boldsymbol\beta_0, H, R)\right]\left(T m_k + T(\hat m_k - m_k)\right) + o(1) \tag{C.2}$$

with $m = (C, \operatorname{Var}\hat{\boldsymbol\beta})$.

The term $B_{T,M}$. $\hat C$ and $\hat\Sigma$ are unbiased for $C$ and $\operatorname{Var}(\hat{\boldsymbol\beta})$. Each entry of $T\hat C$ and $T\hat\Sigma$ is a sum of sample covariances of the coordinates of $\sqrt T(H_T(\hat{\boldsymbol\beta}_m) - H)$ and $\sqrt T(\hat{\boldsymbol\beta}_m - \boldsymbol\beta_0)$. For such a sample covariance $S_M$ with target $c$, $S_M - c$ is the mean of the centred products minus $c$, rescaled by $M/(M-1)$, plus $c/(M-1)$, minus the product of the two sample means. Under (P5), the first part has $M\,\mathbb E(\cdot)^2$ bounded uniformly in $T$ (Chebyshev), the second is deterministic with $\sqrt M|c|/(M-1)$ bounded, and the third has $\mathbb E[\sqrt M|\cdot|]$ bounded (Markov). Hence $\sqrt M B_{T,M} = O_p(1)$ uniformly in $T$ and $M$.

The remaining term goes in $A_{T,M}$. $\mathbb E|\bar{\boldsymbol\beta} - \boldsymbol\beta_0| \le \mathbb E|\hat{\boldsymbol\beta} - \boldsymbol\beta_0| \to 0$ for every $M$, by the triangle inequality, and likewise for $\hat H$ (from the bound on $\mathbb E\|\sqrt T(H_T(\hat{\boldsymbol\beta}) - H)\|$ in (P3b)) and $\hat R$ (from (P4), the convergence it gives with (P1), and Vitali). So $(\bar{\boldsymbol\beta}, \hat H, \hat R)$ converges in probability uniformly in $M$, and by continuity so does $\phi_k(\bar{\boldsymbol\beta}, \hat H, \hat R)$. It multiplies $T m_k$, which is bounded, plus $T(\hat m_k - m_k)$, which is $O_p(1)$ uniformly in $M$. The product, and the $o(1)$ term, are $o_p(1)$ uniformly in $M$. $\square$

The proposition is checked in Lean: `B8_plugin` (the decomposition (C.2) for any estimator linear in the moments with continuous coefficients), `Fplug_linear` and `phiPlug_continuousAt` (the form of (C.1)), `sample_cov_rootM_of_second_moments` (the term $B_{T,M}$ under (P5)), `sample_cov_rootM` (under fourth moments, through `second_moments_of_fourth`) and `sample_mean_uniformlyToZero` with `uniformlyConsistent_pi` (the convergence uniform in $M$), with hypothesis 2 from (P3a), (P3b) and (P4) in `hyp2_beta`, `hyp2_H`, `hyp2_R` and `hyp2_sample_mean`, and the convergence of $R_T(\hat{\boldsymbol\beta})$ in `P4_tendsto_of_P1`. The bounded second moments of $\sqrt T(\hat{\boldsymbol\beta} - \boldsymbol\beta_0)$ used for the term $B_{T,M}$ follow from (P3a) (`second_moment_of_P3a`), and the term $B_{T,M}$ for $\hat C$ and $\hat\Sigma$ under (P3a) and (P5) is in `sample_cov_rootM_Chat` and `sample_cov_rootM_Sigmahat`.

## Appendix D. Exact-moment argument

This appendix gives sufficient conditions for $T\,\mathbb E|\rho_T| \to 0$, which implies $T\,\mathbb E\rho_T \to 0$, the condition under which (5.4) holds for the exact bias (Section 7.4). The OLS case with a linear $g$ is worked out at the end; the general case is described but not carried out.

Write

$$IR_k - IR^{true} = \Lambda_k + \rho_k \tag{D.1}$$

where $\Lambda_k = \nabla g'(\delta_1 + \delta_2) + \tfrac12\delta_1'\nabla^2 g\,\delta_1$ contains the terms up to order $T^{-1}$ and $\rho_k = O_p(T^{-3/2})$. The approximate bias is $\mathbb E\,\Lambda_k$ and

$$\mathbb E\,IR_k - IR^{true} = \mathbb E\,\Lambda_k + \mathbb E\,\rho_k \tag{D.2}$$

so the requirement is

$$\mathbb E\,\rho_k = o\!\left(T^{-1}\right) \tag{D.3}$$

which does not follow from $\rho_k = O_p(T^{-3/2})$. It holds if $\{T^{3/2}\rho_k\}_T$ is uniformly integrable, for which a sufficient condition is

$$\sup_T \mathbb E\left|T^{3/2}\rho_k\right|^{1+\varepsilon} < \infty \tag{D.4}$$

The remainder $\rho_k$ consists of the remainder of the expansion of $\hat{\boldsymbol\beta}$ (the term $a_{-3/2}$ and higher-order terms in Bao and Ullah, 2007, eq. (3), and the Taylor remainder of $s_T$), the Taylor remainder of $g$, bounded by $L_g\|\hat{\boldsymbol\beta} - \boldsymbol\beta_0\|^3$ where $L_g$ is the Lipschitz constant of $\nabla^2 g$, and cross terms such as $\delta_1'\nabla^2 g\,\delta_2$. Let $G = \{\|\hat{\boldsymbol\beta} - \boldsymbol\beta_0\| \le \eta\}$. A route to (D.3), not carried out here, uses the following conditions and steps. Together they are sufficient for (D.3); none is shown to be necessary.

- [ ] (D-a) $\mathbb E\|T^{1/2}s_T(\boldsymbol\beta_0)\|^p = O(1)$ and $\mathbb E\|T^{1/2}(H_T(\boldsymbol\beta_0) - H)\|^p = O(1)$ for $p \ge 3(1+\varepsilon)$, approximately. Under strong mixing these follow componentwise from Yokoyama (1980, Theorem 1): if $\{X_j\}$ is strictly stationary strong mixing with $\mathbb E X_1 = 0$, $\mathbb E|X_1|^{r+\delta} < \infty$ for some $r > 2$ and $\delta > 0$, and $\sum_{i\ge0}(i+1)^{r/2-1}\alpha(i)^{\delta/(r+\delta)} < \infty$, then $\mathbb E|X_1 + \dots + X_n|^r \le K n^{r/2}$. Theorem 2 of the same paper covers bounded $X_j$ under $\sum_{i\ge0}(i+1)^{r/2-1}\alpha(i) < \infty$. An equivalent bound under a different mixing-rate condition is Doukhan (1994, Section 1.4.1, Theorem 2 and Example 1). If $q_t$ depends on finitely many lags of a strong mixing process, it is strong mixing with coefficients shifted by the number of lags.
- [ ] (D-b) $\mathbb E[\sup_{\|\boldsymbol\beta' - \boldsymbol\beta_0\| \le \eta}\|H_T(\boldsymbol\beta')^{-1}\|^p] = O(1)$. Assumption B, which bounds the inverse in probability only, does not exclude near-singular Hessians on events of small probability, which can violate (D.3).
- [ ] (D-c) $\mathbb E M_t^{p} < \infty$ in Assumption C, and $\nabla^2 g$ Lipschitz near $\boldsymbol\beta_0$.
- [ ] (D-d) $\mathbb E[|IR_k - IR^{true}|\,\mathbf 1_{G^c}] = o(T^{-1})$. If the estimator is constrained to a compact parameter space on which $g$ is continuous, $IR_k$ is bounded and the condition is implied by $P(G^c) = o(T^{-1})$, which follows from (D-a) and Markov's inequality for $p > 2$.
- [ ] (D-e) On $G$, bound each component of $\rho_k$ by products of the quantities in (D-a)–(D-c) and apply Hölder's inequality to obtain (D.4); on $G^c$ use (D-d).

For the exact mean of the corrected loss, which is quadratic in $IR_k$, the same route would be applied to the squared terms. If $IR_k$ is bounded, the loss is bounded and only the bounds on $G$ need to be repeated for the squared terms. Compared with Sections 5–6, this route uses higher moments of the simulated variables, an explicit mixing rate, a bound on the inverse Hessian in expectation, and, for the simplification in (D-d), a constrained estimator.

*OLS with a linear $g$.* Here $\hat{\boldsymbol\beta} - \boldsymbol\beta_0 = -H_T^{-1}s_T(\boldsymbol\beta_0)$ exactly, $\nabla^2 g = 0$, and $\rho_k = \nabla g'(\hat{\boldsymbol\beta} - \boldsymbol\beta_0 - \delta_1 - \delta_2)$ with, exactly,

$$\hat{\boldsymbol\beta} - \boldsymbol\beta_0 - \delta_1 - \delta_2 = -H_T^{-1}(H_T - H)\,H^{-1}(H_T - H)\,H^{-1}s_T(\boldsymbol\beta_0) \tag{D.5}$$

from $A^{-1} - B^{-1} + B^{-1}(A - B)B^{-1} = A^{-1}(A - B)B^{-1}(A - B)B^{-1}$. Bounding the norm of (D.5) and using $xyz \le (x^3 + y^3 + z^3)/3$,

$$T^{3/2}\,\mathbb E|\rho_k| \le \|\nabla g\|\,\|H^{-1}\|^2\,\frac{\mathbb E\|H_T^{-1}\|^3 + \mathbb E\|\sqrt T(H_T - H)\|^6 + \mathbb E\|\sqrt T s_T(\boldsymbol\beta_0)\|^3}{3} \tag{D.6}$$

so $\sup_T T^{3/2}\mathbb E|\rho_k| < \infty$, and hence $T\,\mathbb E|\rho_k| \to 0$, when the three moments are bounded in $T$. The last two follow from (D-a) with $p = 6$ and $p = 3$; the first is (D-b) for OLS, a condition on the inverse moments of $X'X/T$. (D.5) and (D.6) are checked in Lean (`B1_ols_remainder`, `B1_ols_remainder_moment`).
