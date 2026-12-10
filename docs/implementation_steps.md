# Bias-corrected IRF matching in the MCS: implementation steps

## 0. Inputs and notation

- CoPs $\theta_1, \dots, \theta_{m_0}$; each can be simulated with independent seeds.
- Auxiliary model: linear local projection (LP) or state-dependent local projection (NLP), estimated by least squares, one regression per horizon $h = 1, \dots, H$. When several responses are matched, $h$ indexes response–horizon pairs.
- For each horizon regression: parameter $\boldsymbol\beta_h \in \mathbb R^{p_h}$, estimating equation $s_T(\boldsymbol\beta) = T^{-1}\sum_t q_t(\boldsymbol\beta) = 0$, IRF $IR(h) = g_h(\hat{\boldsymbol\beta}_h)$.
- Derivatives $q_t$, $\nabla q_t$, $\nabla^2 q_t$, $\nabla g_h$, $\nabla^2 g_h$: closed form or automatic differentiation.
- $n$ MCS runs and $M$ reference runs per CoP; $B$ bootstrap draws on the data.

## 1. Regression rows

On every series, simulated or real, all horizon regressions use the same rows. With $w$ = number of lags + largest horizon + 1, a series of length $N$ gives $N - w + 1$ rows, one per window of $w$ consecutive observations, and $T_h = N - w + 1$ for every $h$. Regressors constructed from the data, such as state weights of the NLP, are computed once on the full series and stored with the rows.

All runs of a CoP (MCS and reference) use the same $T$, initialization and burn-in, and independent seeds. CoPs are simulated independently, without common random numbers.

## 2. Data IRF

1. Build the lag vectors $Y_i = (X_i, \dots, X_{i+w-1})$, $i = 1, \dots, n_0$, $n_0 = n_d - w + 1$, from the observed series $X_1, \dots, X_{n_d}$. Each $Y_i$ gives one row of every horizon regression.
2. For each horizon, estimate $\hat{\boldsymbol\beta}_d$ on exactly these $n_0$ rows, and set $IR^d(h) = g_h(\hat{\boldsymbol\beta}_d)$.

## 3. Reference runs, per CoP

For each CoP, simulate $M$ reference runs, independent of the $n$ MCS runs. For each run $m$ and each horizon regression compute $\hat{\boldsymbol\beta}_m$, $H_{T,m}(\hat{\boldsymbol\beta}_m)_{ac} = \partial s_{T,a}/\partial\beta_c$ and $R_{T,m}(\hat{\boldsymbol\beta}_m)_{acd} = \partial^2 s_{T,a}/\partial\beta_c\partial\beta_d$ at $\hat{\boldsymbol\beta}_m$. Then, with divisor $M - 1$ for all sample covariances:

1. $\bar{\boldsymbol\beta} = M^{-1}\sum_m\hat{\boldsymbol\beta}_m$.
2. $\hat\Sigma_{cd} = (M-1)^{-1}\sum_m(\hat\beta_{m,c} - \bar\beta_c)(\hat\beta_{m,d} - \bar\beta_d)$.
3. $\hat H = M^{-1}\sum_m H_{T,m}(\hat{\boldsymbol\beta}_m)$, $\hat R = M^{-1}\sum_m R_{T,m}(\hat{\boldsymbol\beta}_m)$.
4. $\hat C_a = \sum_c (M-1)^{-1}\sum_m(H_{T,m}(\hat{\boldsymbol\beta}_m)_{ac} - \hat H_{ac})(\hat\beta_{m,c} - \bar\beta_c)$.
5. $\hat v_a = \sum_c\sum_d\hat R_{acd}\hat\Sigma_{cd}$.
6. $\nabla g_h$ and $\nabla^2 g_h$ evaluated at $\bar{\boldsymbol\beta}$.
7. Bias estimate:

$$\hat b(h) = \nabla g_h'\,\hat H^{-1}\left(\tfrac12\hat v - \hat C\right) + \tfrac12\operatorname{tr}\!\left(\nabla^2 g_h\,\hat\Sigma\right) \tag{1}$$

8. Reference mean IRF: $\overline{IR}(h) = M^{-1}\sum_m g_h(\hat{\boldsymbol\beta}_m)$.

For least squares $H_T = T^{-1}\sum_t x_tx_t'$, $R_T = 0$ and $\hat v = 0$. If $g_h$ is linear in $\boldsymbol\beta$, $\nabla^2 g_h = 0$ and (1) reduces to $\hat b(h) = -\nabla g_h'\,\hat H^{-1}\hat C$.

Any scaling of the estimation criterion can be used, provided $s_T$, $H_T$ and $R_T$ are derived from the same one.

## 4. Data bias by block bootstrap

Same bootstrap samples for all horizons.

1. Block length $\ell$: section 5.
2. For $b = 1, \dots, B$: wrap $Y_1, \dots, Y_{n_0}$ circularly ($Y_{n_0+j} = Y_j$); draw $\lceil n_0/\ell\rceil$ starting indices independently and uniformly from $\{1, \dots, n_0\}$; concatenate the blocks $(Y_I, \dots, Y_{I+\ell-1})$; keep the first $n_0$ lag vectors. Let $W_b$ be the $n_0 \times n_0$ diagonal matrix whose $t$-th entry is the number of times $Y_t$ is kept. Build the rows of every horizon regression from the kept lag vectors (with the stored regressors, not recomputed) and compute $\hat{\boldsymbol\beta}^*_b$ for each horizon.
3. Linear term, with $\hat H_d = n_0^{-1}\sum_t\nabla q_t(\hat{\boldsymbol\beta}_d)$ computed once on the data rows:

$$L^*_b = \hat{\boldsymbol\beta}_d - \hat H_d^{-1}\,\frac{1}{n_0}\sum_{t=1}^{n_0}W_{b,tt}\,q_t(\hat{\boldsymbol\beta}_d) \tag{2}$$

For least squares, with design matrix $X$, response $y$ and residuals $u = y - X\hat{\boldsymbol\beta}_d$ on the $n_0$ data rows: $L^*_b = \hat{\boldsymbol\beta}_d + (X'X)^{-1}X'W_bu$ and $\hat{\boldsymbol\beta}^*_b$ solves $X'W_bX\,\hat{\boldsymbol\beta}^*_b = X'W_by$. Compute the Cholesky factor of $X'X$ once.
4. Estimate, for each horizon:

$$\hat b_d(h) = \frac1B\sum_{b=1}^B\left[g_h(\hat{\boldsymbol\beta}^*_b) - g_h(\hat{\boldsymbol\beta}_d) - \nabla g_h(\hat{\boldsymbol\beta}_d)'\left(L^*_b - \hat{\boldsymbol\beta}_d\right)\right] \tag{3}$$

For $g_h$ linear the summand is $g_h(\hat{\boldsymbol\beta}^*_b) - g_h(L^*_b)$.
5. Number of draws: start at $B = 500$ and increase in steps of $500$ until, for every horizon and response, $\hat r_h/\sqrt B \le 0.01\,\hat s_h$, where $\hat r_h$ is the standard deviation over $b$ of the summand of (3) and $\hat s_h$ the standard deviation over $b$ of $g_h(\hat{\boldsymbol\beta}^*_b)$.

Use the circular block bootstrap, not the moving block bootstrap.

## 5. Block length

For a scalar series $Z_1, \dots, Z_N$ with mean $\bar Z$:

1. $\hat R(k) = N^{-1}\sum_{t=1}^{N-|k|}(Z_t - \bar Z)(Z_{t+|k|} - \bar Z)$ and $\hat\rho(k) = \hat R(k)/\hat R(0)$.
2. $\hat q$ = smallest positive integer such that $|\hat\rho(\hat q + j)| < 2\sqrt{\log_{10}N/N}$ for all $j = 1, \dots, K_N$, with $K_N = \max(5, \lceil\sqrt{\log_{10}N}\,\rceil)$.
3. Bandwidth $\kappa = 2\hat q$; flat-top window $\lambda(t) = 1$ for $|t| \le 1/2$, $2(1 - |t|)$ for $1/2 < |t| \le 1$, $0$ otherwise.
4. $\hat G = \sum_{k=-\kappa}^{\kappa}\lambda(k/\kappa)\,|k|\,\hat R(k)$ and $\hat g(0) = \sum_{k=-\kappa}^{\kappa}\lambda(k/\kappa)\,\hat R(k)$.
5. $\hat D_{CB} = \tfrac43\hat g(0)^2$.
6. $\hat\ell(Z) = \text{round}\left((2\hat G^2/\hat D_{CB})^{1/3}N^{1/3}\right)$, set to $1$ if smaller than $1$ and to $n_0$ if larger than $n_0$.

Apply the rule to $Z_t = q_{t,a}(\hat{\boldsymbol\beta}_d)$, $t = 1, \dots, n_0$, for every horizon regression $h$ and every coefficient $a$ with $\partial g_h/\partial\beta_a \neq 0$ at $\hat{\boldsymbol\beta}_d$. Set $\ell$ to the median of the resulting values, rounded to the nearest integer (halves up). Use $\ell$ for the corrected loss, and report $\hat b_d$ also for $\ell - 2, \dots, \ell + 2$, restricted to $[1, n_0]$.

## 6. Per-run losses for the MCS

For each CoP and MCS run $k$, with $IR_k(h) = g_h(\hat{\boldsymbol\beta}_k)$, $c = M/(M+1)$ and $IR^{d*}(h) = IR^d(h) - \hat b_d(h)$:

$$L^{(1)}_k = \frac1H\sum_{h=1}^H\left[\left(IR_k(h) - IR^d(h)\right)^2 - c\left(IR_k(h) - \overline{IR}(h)\right)^2\right] \tag{4}$$

$$L^{(2)}_k = \frac1H\sum_{h=1}^H\left[\left(IR_k(h) - IR^{d*}(h)\right)^2 - c\left(IR_k(h) - \overline{IR}(h)\right)^2 + \hat b(h)^2 - 2\hat b(h)\left(IR_k(h) - IR^{d*}(h)\right)\right] \tag{5}$$

Here $H$ is the number of horizons. $\overline{IR}$, $\hat b$ and $\hat b_d$ come only from the reference runs of that CoP and from the data; nothing estimated from the $n$ MCS runs enters a loss. The per-run losses are the input of the MCS of Seri et al. (2021, Sections 4.1–4.2).

## 7. Monte Carlo study

The benchmark series is a run of length $T$ of a known CoP $0$; each replication conditions on one benchmark draw, as on the US data, and recovery rates are frequencies over replications.

- (A) Loss (4).
- (B) Loss (5) with $\hat b_d = 0$.
- (C) Loss (5) with $\hat b_d$ from (3), computed on the single benchmark series.

Repeat each experiment with $M$ doubled; a change in the results indicates that the reference sampling error is not negligible.
