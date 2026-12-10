# Bias-corrected IRF matching in the Model Confidence Set: assumptions, propositions, proofs

Each symbol is defined where it is first used. Part 1 lists the assumptions, Part 2 the propositions with the labels of the assumptions they use, Part 3 the proofs, Part 4 sufficient conditions for our assumptions, which no proposition uses. Labels L are assumptions from the literature; labels G, P, S and W are ours. Lean theorem names refer to the formal proofs in `lean_proofs/`.

## Part 1. Assumptions

### Literature

- **L1** (Bao and Ullah, 2007, eq. (1), p. 651). For a configuration of parameters (CoP), each simulated run of length $T$ gives the estimate $\hat{\boldsymbol\beta} \in \mathbb R^p$ solving $s_T(\hat{\boldsymbol\beta}) = 0$, with $s_T(\boldsymbol\beta) = T^{-1}\sum_{t=1}^T q_t(\boldsymbol\beta)$ the gradient of the estimation criterion and $q_t$ its contribution at time $t$. $\mathbb E\,s_T(\boldsymbol\beta_0) = 0$ for every $T$, at a unique $\boldsymbol\beta_0$.
- **L2** (Bao and Ullah, 2007, p. 652). $\hat{\boldsymbol\beta}$ is $\sqrt T$-consistent for $\boldsymbol\beta_0$.
- **L3** (Rilstone et al., 1996, Assumption A, p. 374). $\nabla^j q_t(\boldsymbol\beta)$ exists in a neighbourhood of $\boldsymbol\beta_0$ for $j \le 2$, and $\mathbb E\|\nabla^j q_t(\boldsymbol\beta_0)\|^2 < \infty$ for $j = 0, 1, 2$.
- **L4** (Rilstone et al., 1996, Assumption B, p. 374). With

$$H_T(\boldsymbol\beta)_{ac} = \frac{\partial s_{T,a}(\boldsymbol\beta)}{\partial\beta_c} \tag{0.1}$$

the Jacobian of $s_T$ (first index the equation, second the parameter), $H_T(\boldsymbol\beta)^{-1} = O_p(1)$ for $\boldsymbol\beta$ in a neighbourhood of $\boldsymbol\beta_0$, and $H = \mathbb E\,H_T(\boldsymbol\beta_0)$ is nonsingular, as (1.2) requires ($Q = \overline{H_1}^{-1}$ in Bao and Ullah).
- **L5** (Rilstone et al., 1996, Assumption C, p. 374). $\|\nabla^2 q_t(\boldsymbol\beta) - \nabla^2 q_t(\boldsymbol\beta_0)\| \le \|\boldsymbol\beta - \boldsymbol\beta_0\|\,M_t$ in a neighbourhood of $\boldsymbol\beta_0$, with $M_t$ a random variable satisfying $\mathbb E|M_t| \le C < \infty$.

Under L1–L5, with

$$R_T(\boldsymbol\beta)_{acd} = \frac{\partial^2 s_{T,a}(\boldsymbol\beta)}{\partial\beta_c\,\partial\beta_d} \tag{0.2}$$

$R = \mathbb E\,R_T(\boldsymbol\beta_0)$ and $R[x\otimes x]_a = \sum_{c,d}R_{acd}x_cx_d$, Bao and Ullah (2007, eqs. (2)–(3), p. 652) give

$$\hat{\boldsymbol\beta} - \boldsymbol\beta_0 = \delta_1 + \delta_2 + O_p\!\left(T^{-3/2}\right) \tag{1.1}$$

$$\delta_1 = -H^{-1}s_T(\boldsymbol\beta_0) \tag{1.2}$$

$$\delta_2 = -H^{-1}\left(H_T(\boldsymbol\beta_0) - H\right)\delta_1 - \tfrac12 H^{-1}R\left[\delta_1\otimes\delta_1\right] \tag{1.3}$$

with $\delta_1 = O_p(T^{-1/2})$ and $\delta_2 = O_p(T^{-1})$ (their $a_{-1/2}$ and $a_{-1}$), and $\mathbb E\,\delta_1 = 0$ by L1.

- **L6** (Seri et al., 2021, Assumptions A1 and A5, Theorem 2). The Model Confidence Set (MCS) of Seri et al. uses $n$ runs per CoP and one loss per run. With $D_{k,i}$ the loss of run $k$ of CoP $i$ and $\mathcal M^*$ the set of CoPs minimising $\mathbb E\,D_{k,i}$, its $(1-\alpha)$ confidence set $\hat{\mathcal M}_{1-\alpha}$ satisfies $\lim_{n\to\infty}P(\mathcal M^* \subset \hat{\mathcal M}_{1-\alpha}) \ge 1 - \alpha$ if the per-run losses are i.i.d. across runs, independent across CoPs, with finite mean (A1) and finite variance (A5).
- **L7** (Lahiri, 2003, p. 121). The observed data series $X_1, \dots, X_{n_d}$ is stationary and strong mixing with coefficients $\alpha(n)$, and the data statistic $g(\hat{\boldsymbol\beta}_d)$ (G1, W2) is a smooth function $\mathcal H$ of sample means satisfying Condition $D_r$ with $r = 3$ ($\mathcal H$ three times continuously differentiable, with third derivatives bounded by $C(1 + \|x\|^{a_0})$) and Condition $M_r$ with $r = 3 + a_0$ ($\mathbb E\|X_1\|^{2r+\delta} < \infty$ and $1 + \sum_{n\ge1} n^{2r-1}\alpha(n)^{\delta/(2r+\delta)} < \infty$ for some $\delta > 0$). The symbol $\mathcal H$ replaces Lahiri's $H$, which here is the expected Jacobian.

### The map $g$

- **G1.** The statistic of interest is $g(\hat{\boldsymbol\beta})$, with $g: \mathbb R^p \to \mathbb R$ a fixed map of $\boldsymbol\beta$ alone, the same for every run and every $T$; in the application $g$ gives an impulse response at one horizon, and $IR = g(\hat{\boldsymbol\beta})$. A vector of statistics is treated one coordinate at a time, and a statistic that also depends on another estimated quantity is covered only once that quantity is part of $\boldsymbol\beta$.
- **G2.** $g$ is twice differentiable at $\boldsymbol\beta_0$, with gradient $\nabla g$ and Hessian $\nabla^2 g$ there, and on a neighbourhood $\mathcal N$ of $\boldsymbol\beta_0$, for a constant $L_g$,

$$\left|g(\boldsymbol\beta) - g(\boldsymbol\beta_0) - \nabla g'(\boldsymbol\beta - \boldsymbol\beta_0) - \tfrac12(\boldsymbol\beta - \boldsymbol\beta_0)'\nabla^2 g\,(\boldsymbol\beta - \boldsymbol\beta_0)\right| \le L_g\|\boldsymbol\beta - \boldsymbol\beta_0\|^3 \tag{G2}$$

- **G3.** $\nabla g$ and $\nabla^2 g$ are continuous at $\boldsymbol\beta_0$.

### Convergence and uniform integrability

- **P1.** $R_T(\boldsymbol\beta_0) \to R$ in probability, with $R_T$ and $R$ as in (0.2).
- **P1r.** $R_T(\boldsymbol\beta_0) - R = O_p(T^{-1/2})$. It implies P1.
- **PH.** $H_T(\boldsymbol\beta_0) - H = O_p(T^{-1/2})$, with $H_T$ and $H$ as in L4.
- **P3a.** $T\|\delta_1\|^2$ and $T\|\hat{\boldsymbol\beta} - \boldsymbol\beta_0\|^2$ are uniformly integrable over $T$, with $\delta_1$ as in (1.2).
- **P3b.** For all $a, c = 1, \dots, p$, $\{T(H_T(\hat{\boldsymbol\beta})_{ac} - H_{ac})(\hat{\boldsymbol\beta} - \boldsymbol\beta_0)_c\}_T$ and $\{T(H_T(\boldsymbol\beta_0)_{ac} - H_{ac})\delta_{1,c}\}_T$ are uniformly integrable, and $\sup_T\mathbb E\|\sqrt T(H_T(\hat{\boldsymbol\beta}) - H)\| < \infty$.
- **P3c.** $\{T\rho_T\}_T$ is uniformly integrable, where $\rho_T$ is the remainder of the second-order expansion of $g(\hat{\boldsymbol\beta})$, with the derivatives of $g$ at $\boldsymbol\beta_0$:

$$\rho_T = g(\hat{\boldsymbol\beta}) - g(\boldsymbol\beta_0) - \nabla g'(\delta_1 + \delta_2) - \tfrac12\,\delta_1'\nabla^2 g\,\delta_1 \tag{3.1a}$$

- **P4.** $\{R_T(\hat{\boldsymbol\beta})\}_T$ is uniformly integrable.
- **P5.** $\sup_T\mathbb E\|\sqrt T(H_T(\hat{\boldsymbol\beta}) - H)\|^2 < \infty$, $\sup_T\mathbb E\|T(\hat{\boldsymbol\beta} - \boldsymbol\beta_0)(\hat{\boldsymbol\beta} - \boldsymbol\beta_0)'\|^2 < \infty$ and, for all $a, c = 1, \dots, p$, $\sup_T\mathbb E[(T(H_T(\hat{\boldsymbol\beta})_{ac} - H_{ac})(\hat{\boldsymbol\beta} - \boldsymbol\beta_0)_c)^2] < \infty$.

### Simulation design

For each CoP there are $n$ MCS runs, indexed by $k$, and $M$ reference runs, indexed by $m$; $IR_k = g(\hat{\boldsymbol\beta}_k)$ is the IRF of MCS run $k$. From the reference runs alone are computed $\overline{IR} = M^{-1}\sum_m g(\hat{\boldsymbol\beta}_m)$ and the bias estimate $\hat b$ of B8; from the data alone, the data IRF $IR^d = g(\hat{\boldsymbol\beta}_d)$ (W2) and the data bias estimate $\hat b_d$ of DB2.

- **S1.** All runs of a CoP, MCS and reference, have the same $T$, initialization and burn-in, and independent seeds, so they are i.i.d.
- **S2.** The reference runs of a CoP are independent of its MCS runs and of the data.
- **S3.** CoPs are simulated independently, without common random numbers, and each CoP has its own reference runs.
- **S4.** Each per-run loss depends only on run $k$, on $\overline{IR}$, $\hat b$, $\hat b_d$ and on the data.
- **S5.** $IR_k$ has finite variance.
- **S6.** $IR_k$ has finite fourth moment.

### Data-side bootstrap

Let $w$ be the number of lags plus the largest horizon plus one, and $Y_i = (X_i, \dots, X_{i+w-1})$, $i = 1, \dots, n_0$, $n_0 = n_d - w + 1$, the lag vectors of the data $X_t$ of L7; each $Y_i$ gives one row of every horizon regression. Draw $b = 1, \dots, B$ of the circular block bootstrap with block length $\ell$ wraps $Y_1, \dots, Y_{n_0}$ on a circle, draws $\lceil n_0/\ell\rceil$ starting points uniformly on $\{1, \dots, n_0\}$, concatenates the blocks of $\ell$ consecutive lag vectors and keeps the first $n_0$. $W_b$ is the $n_0\times n_0$ diagonal matrix whose $t$-th entry $W_{b,tt}$ is the number of times $Y_t$ is kept, and $\mathbb E^*$ is the expectation over bootstrap draws given the data.

- **W1.** $\mathbb E^*[W_b] = I$.
- **W2.** The data estimate $\hat{\boldsymbol\beta}_d$ solves $\sum_{t=1}^{n_0}q_t(\hat{\boldsymbol\beta}_d) = 0$ on exactly the $n_0$ rows obtained from the lag vectors, and every row of a bootstrap regression is one of these rows; the bootstrap estimate $\hat{\boldsymbol\beta}^*_b$ solves $\sum_t W_{b,tt}\,q_t(\hat{\boldsymbol\beta}^*_b) = 0$.
- **W3.** For least squares with a linear $g$, with $\hat H_d = n_0^{-1}\sum_t\nabla q_t(\hat{\boldsymbol\beta}_d)$ and

$$L^*_b = \hat{\boldsymbol\beta}_d - \hat H_d^{-1}\frac{1}{n_0}\sum_{t=1}^{n_0}W_{b,tt}\,q_t(\hat{\boldsymbol\beta}_d) \tag{4.1}$$

there are constants $K$ and $c_0 > 0$ with $n_0^2\,\mathbb E^*[(g(\hat{\boldsymbol\beta}^*_b) - g(L^*_b))^2] \le K$ and $n_0\,\mathbb E^*[(\nabla g'(L^*_b - \hat{\boldsymbol\beta}_d))^2] \ge c_0$.

## Part 2. Propositions

Each proposition, and each part of a proposition, lists all the assumptions it uses, by label.

**T1.** Let $IR^{true} = g(\boldsymbol\beta_0)$, $\mu = \mathbb E\,IR_k$, $b = \mu - IR^{true}$ the finite-sample bias and $\sigma^2 = \operatorname{Var}(IR_k)$, with $IR^d$ held fixed. Under S5,

$$\mathbb E\left(IR_k - IR^d\right)^2 = \left(IR^{true} - IR^d\right)^2 + \sigma^2 + b^2 + 2b\left(IR^{true} - IR^d\right) \tag{2.1}$$

and the last three terms equal

$$N = \sigma^2 - b^2 + 2b\left(\mu - IR^d\right) \tag{2.2}$$

**T2.** Let $h = 1, \dots, H$ index the horizons ($H$ denotes their number in this item and in T3 only), and consider the targets

$$\frac1H\sum_{h=1}^H\left(\mathbb E\,IR_{k,i}(h) - IR^d(h)\right)^2 \tag{2.8}$$

$$\frac1H\sum_{h=1}^H\left(IR^{true}_i(h) - \left(IR^d(h) - b_d(h)\right)\right)^2 \tag{2.9}$$

for CoP $i$, where (2.8) keeps the finite-sample bias on both sides and (2.9) removes it from both sides. Write $IR^d = IR^{true}_d + b_d + u_d$, with $IR^{true}_d$ the auxiliary-model IRF at the pseudo-true parameter of the data-generating process, $b_d$ the finite-sample bias of $IR^d$ and $\mathbb E\,u_d = 0$. Removing $b$ from the simulated side only targets $(IR^{true}_i - IR^d)^2$; averaged over data draws, its minimiser is where $IR^{true}_i$ is close to $IR^{true}_d + b_d$, not where $IR^{true}_i = IR^{true}_d$. If the data are a run of CoP $0$ of the same length, generated under S1, then $\mathbb E\,IR^d = IR^{true}_0 + b_0 = \mathbb E\,IR_{k,0}$: (2.8) is centred at CoP $0$ and the simulation-only correction is not. (2.8) and (2.9) are coherent targets.

**T3.** Let $c = M/(M+1)$ and $IR^{d*} = IR^d - \hat b_d$. The corrected losses of run $k$, targeting (2.8) and (2.9), are, with $h$ and $H$ as in T2,

$$L^{(1)}_k = \frac1H\sum_{h=1}^H\left[\left(IR_k(h) - IR^d(h)\right)^2 - c\left(IR_k(h) - \overline{IR}(h)\right)^2\right] \tag{2.10}$$

$$L^{(2)}_k = \frac1H\sum_{h=1}^H\left[\left(IR_k(h) - IR^{d*}(h)\right)^2 - c\left(IR_k(h) - \overline{IR}(h)\right)^2 + \hat b(h)^2 - 2\hat b(h)\left(IR_k(h) - IR^{d*}(h)\right)\right] \tag{2.11}$$

Let $D = IR^d$ for (2.10) and $D = IR^{d*}$ for (2.11). Under S2 and S5, if $\hat b = b$ and $\hat b_d = b_d$,

$$\mathbb E\left[\left(IR_k - D\right)^2 - \sigma^2 + b^2 - 2b\left(IR_k - D\right)\right] = \left(IR^{true} - D\right)^2 \tag{2.3}$$

**T4.** Under S1, S2, S3 and S4, conditional on the reference runs and the data, the corrected losses (2.10) and (2.11) of T3 are i.i.d. across runs and independent across CoPs, so A1 of L6 holds conditionally. Under S1, S2, S3, S4 and S6, the losses also have finite variance, A5 holds, and L6 applies to the conditional mean of the loss.

**T5.** Under S1, S2 and S5, with $c$ as in T3,

$$\mathbb E\left(IR_k - \overline{IR}\right)^2 = \frac{M+1}{M}\,\sigma^2 \tag{2.4}$$

and the conditional mean of $c\,(IR_k - \overline{IR})^2$ given the reference runs differs from $\sigma^2$ by

$$\frac{\sigma^2}{M+1} - c\left(\mu - \overline{IR}\right)^2 \tag{2.5}$$

which has mean zero. Under S1, S2 and S6, with $\mu_4$ the fourth central moment of $IR_k$, $\kappa = \mu_4/\sigma^4$ and $\hat\sigma^2$ the sample variance of the $M$ reference IRFs with divisor $M - 1$,

$$\mathbb E\left(\overline{IR} - \mu\right)^4 = \frac{\mu_4 + 3(M-1)\sigma^4}{M^3} \tag{2.5a}$$

$$\operatorname{Var}\!\left(\left(\overline{IR} - \mu\right)^2\right) = \frac{2\sigma^4}{M^2} + \frac{(\kappa - 3)\sigma^4}{M^3} \tag{2.5b}$$

$$\operatorname{Var}(\hat\sigma^2) = \frac{\mu_4}{M} - \frac{\sigma^4(M-3)}{M(M-1)} \tag{2.5c}$$

**T6.** Under S2, if $\mathbb E\,\hat b = b$, the unconditional mean of the gap between the conditional mean of (2.11) and the target (2.9) due to the bias terms at one horizon,

$$\hat b^2 - b^2 - 2\left(\hat b - b\right)\left(\mu - IR^{d*}\right) \tag{2.6}$$

is $\operatorname{Var}(\hat b)$. With no assumption, with $e_d = \hat b_d - b_d$, the loss differential between CoPs $i$ and $k$ changes, exactly, by

$$2\,e_d\left(IR^{true}_i - IR^{true}_k\right) \tag{2.7}$$

**B1.** Let $\Sigma = \mathbb E\,\delta_1\delta_1'$, $\rho_T$ as in (3.1a), and $(R\circ\Sigma)_a = \sum_c\sum_d R_{acd}\Sigma_{cd}$.

(a) Under L1–L5, G1 and G2, $\rho_T = O_p(T^{-3/2})$.

(b) Under L1–L5, G1, G2, P3a and P3b, $\delta_2$ and $\delta_1'\nabla^2 g\,\delta_1$ are integrable and

$$\mathbb E\left[\nabla g'(\delta_1 + \delta_2) + \tfrac12\,\delta_1'\nabla^2 g\,\delta_1\right] = \nabla g'\,\mathbb E\,\delta_2 + \tfrac12\operatorname{tr}(\nabla^2 g\,\Sigma) \tag{3.0}$$

(c) Under L1–L5, G1, G2, P3a, P3b and P3c, $g(\hat{\boldsymbol\beta})$ is integrable and the exact bias $b$ of T1 satisfies

$$b = \nabla g'\,\mathbb E\,\delta_2 + \tfrac12\operatorname{tr}\!\left(\nabla^2 g\,\Sigma\right) + o\!\left(T^{-1}\right) \tag{3.1}$$

where

$$\mathbb E\,\delta_2 = -H^{-1}\left(\mathbb E\left[(H_T(\boldsymbol\beta_0) - H)\,\delta_1\right] + \tfrac12 R\circ\Sigma\right) \tag{3.1c}$$

**B2.** Let $v = R\circ\Sigma$, with $R\circ\Sigma$ as in B1. Under L1–L5 and P3a,

$$\mathbb E\left[-\tfrac12 H^{-1}R[\delta_1\otimes\delta_1]\right] = -\tfrac12 H^{-1}v \tag{3.2}$$

**B3.** Let $C$ be the exact covariance

$$C_a = \sum_c\operatorname{Cov}\!\left(H_T(\hat{\boldsymbol\beta})_{ac},\ \hat\beta_c\right) \tag{3.3}$$

and $\tilde C_a = \mathbb E[(H_T(\boldsymbol\beta_0) - H)\,\delta_1]_a + v_a$, with $v$ as in B2.

(a) Under L1–L5, P1r and PH,

$$\left(H_T(\hat{\boldsymbol\beta})_{ac} - H_{ac}\right)(\hat{\boldsymbol\beta} - \boldsymbol\beta_0)_c = \left(H_T(\boldsymbol\beta_0)_{ac} - H_{ac}\right)\delta_{1,c} + \sum_d R_{acd}\delta_{1,d}\delta_{1,c} + O_p\!\left(T^{-3/2}\right) \tag{3.6}$$

(b) Under L1–L5, P1, PH, P3a and P3b,

$$T\left(C_a - \tilde C_a\right) \to 0 \tag{3.4}$$

**B4.** With $v$ as in B2 and $C$ as in B3, under L1–L5, G1, G2, P1, PH, P3a, P3b and P3c,

$$\mathbb E\,\delta_2 = -H^{-1}C + \tfrac12 H^{-1}v + o\!\left(T^{-1}\right) \tag{3.7}$$

$$b = \nabla g'\,H^{-1}\left(\tfrac12 v - C\right) + \tfrac12\operatorname{tr}\!\left(\nabla^2 g\,\Sigma\right) + o\!\left(T^{-1}\right) \tag{3.8}$$

and (3.8) holds with $\operatorname{Var}(\hat{\boldsymbol\beta})$ in place of $\Sigma$, in $v$ and in the trace.

**B5.** Under L4, replacing $s_T$ by $\lambda s_T$, $\lambda \neq 0$, leaves (3.8) unchanged.

**B6.** For least squares, with regressors $x_t$ and response $y_t$, $s_T(\boldsymbol\beta) = T^{-1}\sum_t x_t(x_t'\boldsymbol\beta - y_t)$, $H_T = T^{-1}\sum_t x_t x_t'$ does not depend on $\boldsymbol\beta$, $R_T = 0$, $v = 0$ and $C_a = \sum_c\operatorname{Cov}(H_{T,ac}, \hat\beta_c)$. If moreover $g$ is linear, then under L1–L5, G1, P1, PH, P3a, P3b and P3c,

$$b = -\nabla g'H^{-1}C + o\!\left(T^{-1}\right) \tag{3.8a}$$

**B7.** Under L1–L5 and P3a,

$$\operatorname{Var}(\hat{\boldsymbol\beta}) = \Sigma + o\!\left(T^{-1}\right) \tag{3.9}$$

**B8.** Let

$$F(\boldsymbol\beta, H, R, C, \Sigma) = \nabla g(\boldsymbol\beta)'H^{-1}\left(\tfrac12 R\circ\Sigma - C\right) + \tfrac12\operatorname{tr}\!\left(\nabla^2 g(\boldsymbol\beta)\Sigma\right) \tag{3.10}$$

and $\hat b = F(\bar{\boldsymbol\beta}, \hat H, \hat R, \hat C, \hat\Sigma)$, with $\bar{\boldsymbol\beta}$, $\hat H$, $\hat R$ the sample means over the $M$ reference runs of $\hat{\boldsymbol\beta}_m$, $H_T(\hat{\boldsymbol\beta}_m)$, $R_T(\hat{\boldsymbol\beta}_m)$, and $\hat\Sigma$, $\hat C_a = \sum_c\widehat{\operatorname{Cov}}(H_T(\hat{\boldsymbol\beta}_m)_{ac}, \hat\beta_{m,c})$ the sample covariances with divisor $M - 1$. Under L1–L5, G1, G2, G3, P1, PH, P3a, P3b, P3c, P4, P5, S1 and S2, $T(\hat b - b) = A_{T,M} + B_{T,M}$ with

$$\sup_{M \ge 2} P\left(|A_{T,M}| > \eta\right) \xrightarrow[T \to \infty]{} 0 \ \ \forall \eta > 0, \qquad \sup_{T,\ M \ge 2} P\left(\sqrt M\,|B_{T,M}| > K\right) \xrightarrow[K \to \infty]{} 0 \tag{3.11}$$

**DB1.** For the circular block bootstrap, $\mathbb E^*[W_b] = I$.

**DB2.** With $L^*_b$ as in (4.1), the data bias estimate

$$\hat b_d = \frac1B\sum_{b=1}^B\left[g(\hat{\boldsymbol\beta}^*_b) - g(\hat{\boldsymbol\beta}_d) - \nabla g(\hat{\boldsymbol\beta}_d)'\left(L^*_b - \hat{\boldsymbol\beta}_d\right)\right] \tag{4.2}$$

satisfies, under W1 and W2, for every $B$,

$$\mathbb E^*\!\left[\hat b_d\right] = \mathbb E^*\!\left[g(\hat{\boldsymbol\beta}^*)\right] - g(\hat{\boldsymbol\beta}_d) \tag{4.3}$$

For least squares with a linear $g$, under W1, W2 and W3, the ratio of the Monte Carlo variance of the summand of (4.2) to that of $g(\hat{\boldsymbol\beta}^*_b) - g(\hat{\boldsymbol\beta}_d)$ is at most $(8K/c_0)/n_0$ for large $n_0$.

**DB3.** For least squares, with $X$ and $y$ the design matrix and response built from the $n_0$ data rows, $q_t(\boldsymbol\beta) = x_t(x_t'\boldsymbol\beta - y_t)$ and $u = y - X\hat{\boldsymbol\beta}_d$: $q_t(\hat{\boldsymbol\beta}_d) = -x_tu_t$, $\hat H_d = X'X/n_0$, $L^*_b = \hat{\boldsymbol\beta}_d + (X'X)^{-1}X'W_bu$, and $\hat{\boldsymbol\beta}^*_b$ solves $X'W_bX\hat{\boldsymbol\beta}^*_b = X'W_by$.

**DB4** (inference from Lahiri, 2003, Theorems 5.1(a)–(b) and 5.2(a)–(b), pp. 121–122). Under L7, the block-bootstrap estimators of the bias and of the variance of $g(\hat{\boldsymbol\beta}_d)$ both have bias $n_d^{-1}\ell^{-1}A_j + o(n_d^{-1}\ell^{-1})$, with $A_j$ constants depending on the process, and variance of order $n_d^{-3}\ell$, so both have relative bias of order $\ell^{-1}$ and relative noise of order $(\ell/n_d)^{1/2}$. Rebuilding the data bias from bootstrap second moments through (3.8) is therefore not more accurate to first order than (4.3).

**DB5** (inference from DB4). Under L7, the block length that balances the relative bias $\ell^{-1}$ and the relative noise $(\ell/n_d)^{1/2}$ is of order $n_d^{1/3}$; with $n_d = 188$, $\ell \approx 5$–$6$ and both relative errors are of the order of 20%. Constants are not computed, so only the order is justified.

## Part 3. Proofs

**T1.** $\mathbb E(IR_k - IR^d)^2 = (\mu - IR^d)^2 + \sigma^2$, and $\mu = IR^{true} + b$ gives (2.1). Substituting $IR^{true} = \mu - b$ in $b^2 + 2b(IR^{true} - IR^d)$ gives $-b^2 + 2b(\mu - IR^d)$, hence (2.2). $\square$

**T2.** $\mathbb E(IR^{true}_i - IR^d)^2 = (IR^{true}_i - IR^{true}_d - b_d)^2 + \operatorname{Var}(u_d)$, minimised at $IR^{true}_i = IR^{true}_d + b_d$. If the data are a run of CoP $0$ of the same length under S1, $IR^d$ has the distribution of $IR_{k,0}$, so $\mathbb E\,IR^d = \mathbb E\,IR_{k,0} = IR^{true}_0 + b_0$. $\square$

**T3.** By S2, $IR_k$ is independent of $D$. $\mathbb E(IR_k - D)^2 = (\mu - D)^2 + \sigma^2$ and $\mathbb E[-2b(IR_k - D)] = -2b(\mu - D)$, so the left side of (2.3) is $(\mu - D)^2 - 2b(\mu - D) + b^2 = (\mu - b - D)^2 = (IR^{true} - D)^2$. $\square$

**T4.** Given the reference runs and the data, $\overline{IR}$, $\hat b$ and $\hat b_d$ are constants by S2, so by S4 each corrected loss is a fixed function of run $k$. By S1 the runs are i.i.d., so the losses are i.i.d. across $k$; by S3 they are independent across CoPs. The losses (2.10) and (2.11) are quadratic in $IR_k$ with coefficients fixed given the reference runs and the data, so S6 gives them finite variance. $\square$

**T5.** By S1 and S2, $IR_k$ and $\overline{IR}$ are independent with common mean $\mu$, and $\operatorname{Var}(\overline{IR}) = \sigma^2/M$, which gives (2.4). The conditional mean of $c\,(IR_k - \overline{IR})^2$ is $c[\sigma^2 + (\mu - \overline{IR})^2]$, which gives (2.5), with mean $\sigma^2/(M+1) - c\,\sigma^2/M = 0$. (2.5a) is the fourth moment of a mean of $M$ i.i.d. variables, (2.5b) follows by subtracting $(\sigma^2/M)^2$, and (2.5c) is the variance of the sample variance of $M$ i.i.d. variables. $\square$

*Lean:* `eq_2_5a`, `eq_2_5b`, `gap_variance`, `gap_sd_ratio`, `sample_variance_moments`.

**T6.** By S2, $\hat b$ is independent of $IR^{d*}$, so the cross term of (2.6) has mean $-2\,\mathbb E(\hat b - b)\,\mathbb E(\mu - IR^{d*}) = 0$, and $\mathbb E(\hat b^2 - b^2) = \operatorname{Var}(\hat b)$. For (2.7), the differential $(IR^{true}_i - D)^2 - (IR^{true}_k - D)^2 = (IR^{true}_i)^2 - (IR^{true}_k)^2 - 2D(IR^{true}_i - IR^{true}_k)$ is linear in $D$, and $D$ changes by $-e_d$. $\square$

**B1.** $\nabla g$ and $\nabla^2 g$ are evaluated at $\boldsymbol\beta_0$ and are non-random. Let $e_T$ be the remainder of (1.1) and $d_T = \delta_2 + e_T$, so that

$$e_T = \hat{\boldsymbol\beta} - \boldsymbol\beta_0 - \delta_1 - \delta_2 = O_p\!\left(T^{-3/2}\right) \tag{B1.1}$$

$$\hat{\boldsymbol\beta} - \boldsymbol\beta_0 = \delta_1 + d_T, \qquad d_T = O_p\!\left(T^{-1}\right) \tag{B1.2}$$

(a) $\rho_T$ has two sources: the Taylor remainder of $g$ around $\boldsymbol\beta_0$, and the error made by replacing $\hat{\boldsymbol\beta} - \boldsymbol\beta_0$ with $\delta_1 + \delta_2$ in the first- and second-order terms. By (3.1a),

$$\rho_T = g(\hat{\boldsymbol\beta}) - g(\boldsymbol\beta_0) - \nabla g'(\delta_1 + \delta_2) - \tfrac12\,\delta_1'\nabla^2 g\,\delta_1 \tag{B1.3}$$

Adding and subtracting $\nabla g'(\hat{\boldsymbol\beta} - \boldsymbol\beta_0)$ and $\tfrac12(\hat{\boldsymbol\beta} - \boldsymbol\beta_0)'\nabla^2 g\,(\hat{\boldsymbol\beta} - \boldsymbol\beta_0)$,

$$\rho_T = r_1 + \nabla g'\left(\hat{\boldsymbol\beta} - \boldsymbol\beta_0 - \delta_1 - \delta_2\right) + \tfrac12\left[(\hat{\boldsymbol\beta} - \boldsymbol\beta_0)'\nabla^2 g\,(\hat{\boldsymbol\beta} - \boldsymbol\beta_0) - \delta_1'\nabla^2 g\,\delta_1\right] \tag{B1.4}$$

where

$$r_1 = g(\hat{\boldsymbol\beta}) - g(\boldsymbol\beta_0) - \nabla g'(\hat{\boldsymbol\beta} - \boldsymbol\beta_0) - \tfrac12(\hat{\boldsymbol\beta} - \boldsymbol\beta_0)'\nabla^2 g\,(\hat{\boldsymbol\beta} - \boldsymbol\beta_0) \tag{B1.5}$$

The second term of (B1.4) is $\nabla g'e_T$. The third arises because the quadratic term of (3.1a) is evaluated at $\delta_1$ instead of $\hat{\boldsymbol\beta} - \boldsymbol\beta_0$; substituting (B1.2) and expanding the quadratic form,

$$\rho_T = r_1 + \nabla g'e_T + \tfrac12\left[\delta_1'\nabla^2 g\,d_T + d_T'\nabla^2 g\,\delta_1 + d_T'\nabla^2 g\,d_T\right] \tag{B1.6}$$

The bound (G2) holds only on $\mathcal N$; since $\hat{\boldsymbol\beta}$ lies in $\mathcal N$ with probability tending to one, it carries over to a statement in probability. Fix $\varepsilon > 0$. By L2 there are $K_0$ and $T_1$ with $P(\sqrt T\|\hat{\boldsymbol\beta} - \boldsymbol\beta_0\| > K_0) < \varepsilon/2$ for $T \ge T_1$, and, since $\sqrt T$-consistency implies consistency, $T_2$ with $P(\hat{\boldsymbol\beta} \notin \mathcal N) < \varepsilon/2$ for $T \ge T_2$. On $\{\hat{\boldsymbol\beta} \in \mathcal N\}$, G2 gives

$$T^{3/2}|r_1| \le L_g\left(\sqrt T\|\hat{\boldsymbol\beta} - \boldsymbol\beta_0\|\right)^3 \tag{B1.7}$$

With $K = L_gK_0^3$, for $T \ge \max(T_1, T_2)$,

$$P\!\left(T^{3/2}|r_1| > K\right) \le P(\hat{\boldsymbol\beta} \notin \mathcal N) + P\!\left(\sqrt T\|\hat{\boldsymbol\beta} - \boldsymbol\beta_0\| > K_0\right) < \varepsilon \tag{B1.8}$$

so $r_1 = O_p(T^{-3/2})$. Further, $|\nabla g'e_T| \le \|\nabla g\|\,\|e_T\| = O_p(T^{-3/2})$ by (B1.1), and by (B1.2) and $\delta_1 = O_p(T^{-1/2})$,

$$|\delta_1'\nabla^2 g\,d_T| \le \|\nabla^2 g\|\,\|\delta_1\|\,\|d_T\| = O_p\!\left(T^{-1/2}\right)O_p\!\left(T^{-1}\right) = O_p\!\left(T^{-3/2}\right) \tag{B1.9}$$

the same bound holds for $d_T'\nabla^2 g\,\delta_1$, and

$$|d_T'\nabla^2 g\,d_T| \le \|\nabla^2 g\|\,\|d_T\|^2 = O_p\!\left(T^{-2}\right) \tag{B1.10}$$

Summing the four terms of (B1.6), $\rho_T = O_p(T^{-3/2})$.

(b) The expectations in (3.0) exist if $\delta_1'\nabla^2 g\,\delta_1$ and $\delta_2$ are integrable for each $T$; for this, uniform integrability enters only through the finiteness of first moments that it implies. For every $T$: by P3a, $\mathbb E\|\delta_1\|^2 < \infty$; by P3b, $\mathbb E|(H_T(\boldsymbol\beta_0)_{ac} - H_{ac})\delta_{1,c}| < \infty$ for all $a, c$. By the Cauchy–Schwarz inequality, $\mathbb E\|\delta_1\| \le (\mathbb E\|\delta_1\|^2)^{1/2} < \infty$, so $\delta_1$ is integrable. Since $|\delta_1'\nabla^2 g\,\delta_1| \le \|\nabla^2 g\|\,\|\delta_1\|^2$,

$$\mathbb E\left|\delta_1'\nabla^2 g\,\delta_1\right| \le \|\nabla^2 g\|\,\mathbb E\|\delta_1\|^2 < \infty \tag{B1.11}$$

The $a$-th entry of $(H_T(\boldsymbol\beta_0) - H)\delta_1$ is $\sum_c(H_T(\boldsymbol\beta_0)_{ac} - H_{ac})\delta_{1,c}$, so

$$\mathbb E\left|\left[(H_T(\boldsymbol\beta_0) - H)\delta_1\right]_a\right| \le \sum_c\mathbb E\left|(H_T(\boldsymbol\beta_0)_{ac} - H_{ac})\delta_{1,c}\right| < \infty \tag{B1.12}$$

The $a$-th entry of $R[\delta_1\otimes\delta_1]$ is $\sum_c\sum_d R_{acd}\delta_{1,c}\delta_{1,d}$, so

$$\mathbb E\left|R[\delta_1\otimes\delta_1]_a\right| \le \sum_c\sum_d|R_{acd}|\,\mathbb E|\delta_{1,c}\delta_{1,d}| \le \Big(\sum_c\sum_d|R_{acd}|\Big)\,\mathbb E\|\delta_1\|^2 < \infty \tag{B1.13}$$

Each entry of $\delta_2$ in (1.3) is a linear combination, with the non-random coefficients of $H^{-1}$, of the integrable variables in (B1.12) and (B1.13); hence $\delta_2$ is integrable. By linearity of expectation,

$$\mathbb E\left[\nabla g'(\delta_1 + \delta_2) + \tfrac12\,\delta_1'\nabla^2 g\,\delta_1\right] = \nabla g'\,\mathbb E\,\delta_1 + \nabla g'\,\mathbb E\,\delta_2 + \tfrac12\,\mathbb E\left[\delta_1'\nabla^2 g\,\delta_1\right] \tag{B1.14}$$

By L1, $\mathbb E\,\delta_1 = -H^{-1}\mathbb E\,s_T(\boldsymbol\beta_0) = \boldsymbol 0$, so

$$\mathbb E\left[\nabla g'(\delta_1 + \delta_2) + \tfrac12\,\delta_1'\nabla^2 g\,\delta_1\right] = \nabla g'\,\mathbb E\,\delta_2 + \tfrac12\,\mathbb E\Big[\sum_c\sum_d(\nabla^2 g)_{cd}\,\delta_{1,c}\delta_{1,d}\Big] \tag{B1.15}$$

By linearity and $\Sigma_{cd} = \mathbb E[\delta_{1,c}\delta_{1,d}] = \Sigma_{dc}$,

$$\mathbb E\left[\nabla g'(\delta_1 + \delta_2) + \tfrac12\,\delta_1'\nabla^2 g\,\delta_1\right] = \nabla g'\,\mathbb E\,\delta_2 + \tfrac12\sum_c\sum_d(\nabla^2 g)_{cd}\,\Sigma_{dc} \tag{B1.16}$$

Since $\sum_c\sum_d(\nabla^2 g)_{cd}\Sigma_{dc} = \operatorname{tr}(\nabla^2 g\,\Sigma)$, this is (3.0).

(c) Part (a) controls $\rho_T$ only in probability, which does not bound its expectation: a sequence can converge to zero in probability while its mean does not, and P3c excludes this. By P3c, $\sup_T\mathbb E|T\rho_T| < \infty$, so $\rho_T$ is integrable. By (3.1a), $g(\hat{\boldsymbol\beta})$ is the sum of the constant $g(\boldsymbol\beta_0)$ and of $\nabla g'(\delta_1 + \delta_2)$, $\tfrac12\delta_1'\nabla^2 g\,\delta_1$ and $\rho_T$, of which the first two are integrable by (b); hence $g(\hat{\boldsymbol\beta})$ is integrable, and

$$b = \mathbb E\,g(\hat{\boldsymbol\beta}) - g(\boldsymbol\beta_0) \tag{B1.17}$$

By (3.1a) and linearity,

$$b = \mathbb E\left[\nabla g'(\delta_1 + \delta_2) + \tfrac12\,\delta_1'\nabla^2 g\,\delta_1\right] + \mathbb E\,\rho_T \tag{B1.18}$$

By (3.0),

$$b = \nabla g'\,\mathbb E\,\delta_2 + \tfrac12\operatorname{tr}(\nabla^2 g\,\Sigma) + \mathbb E\,\rho_T \tag{B1.19}$$

Fix $\eta > 0$ and $\varepsilon > 0$; by (a) there are $K$ and $T_0$ with $P(T^{3/2}|\rho_T| > K) < \varepsilon$ for $T \ge T_0$. For $T \ge \max(T_0, K^2/\eta^2)$, $\eta T^{1/2} \ge K$ and

$$P\!\left(|T\rho_T| > \eta\right) = P\!\left(T^{3/2}|\rho_T| > \eta T^{1/2}\right) \le P\!\left(T^{3/2}|\rho_T| > K\right) < \varepsilon \tag{B1.20}$$

so $T\rho_T \to 0$ in probability. The $T\rho_T$ are in $L^1$ and $\{|T\rho_T|\}_T$ is uniformly integrable by P3c, so Kallenberg (1997, Proposition 3.12) with $p = 1$ and limit $0$ gives

$$T\,\mathbb E|\rho_T| \to 0 \tag{B1.21}$$

Since $|T\,\mathbb E\,\rho_T| \le T\,\mathbb E|\rho_T|$, $\mathbb E\,\rho_T = o(T^{-1})$, and (B1.19) gives (3.1). By (1.3),

$$\mathbb E\,\delta_2 = \mathbb E\left[-H^{-1}(H_T(\boldsymbol\beta_0) - H)\delta_1 - \tfrac12H^{-1}R[\delta_1\otimes\delta_1]\right] \tag{B1.22}$$

By (b) both terms are integrable, and $H^{-1}$ is non-random, so by linearity

$$\mathbb E\,\delta_2 = -H^{-1}\,\mathbb E\left[(H_T(\boldsymbol\beta_0) - H)\delta_1\right] - \tfrac12H^{-1}\,\mathbb E\,R[\delta_1\otimes\delta_1] \tag{B1.23}$$

Since $R$ is non-random, the $a$-th entry of the last expectation is

$$\mathbb E\,R[\delta_1\otimes\delta_1]_a = \sum_c\sum_d R_{acd}\,\mathbb E[\delta_{1,c}\delta_{1,d}] = \sum_c\sum_d R_{acd}\,\Sigma_{cd} = (R\circ\Sigma)_a \tag{B1.24}$$

Substituting (B1.24) into (B1.23) gives (3.1c). $\square$

*Lean:* `B1_expansion_remainder`, `B1_expansion_bias`, `B1_exact_bias_of_P3`, `B1_exact_bias`. `B1_exact_bias` takes $T\,\mathbb E|\rho_T| \to 0$ as hypothesis; the step (B1.20)–(B1.21) from P3c is not checked in Lean.

**B2.** $R$ is non-random and $(R[\delta_1\otimes\delta_1])_a = \sum_{c,d}R_{acd}\delta_{1,c}\delta_{1,d}$, whose mean is $(R\circ\Sigma)_a = v_a$; $\Sigma$ is finite by P3a. $\square$

**B3.** Step 1. By the mean value theorem and L5,

$$H_T(\hat{\boldsymbol\beta})_{ac} = H_T(\boldsymbol\beta_0)_{ac} + \sum_d R_T(\boldsymbol\beta_0)_{acd}(\hat{\boldsymbol\beta} - \boldsymbol\beta_0)_d + r_{ac} \tag{3.5}$$

with $|r_{ac}| \le \|\hat{\boldsymbol\beta} - \boldsymbol\beta_0\|^2\,\bar M_T$ and $\bar M_T = T^{-1}\sum_t M_t = O_p(1)$ by Markov's inequality and $\mathbb E|M_t| \le C$, so $r = O_p(T^{-1})$ by L2.

Step 2. By (1.1), $\hat{\boldsymbol\beta} - \boldsymbol\beta_0 = \delta_1 + O_p(T^{-1})$. With P1r, $\sum_d R_T(\boldsymbol\beta_0)_{acd}(\hat{\boldsymbol\beta} - \boldsymbol\beta_0)_d = \sum_d R_{acd}\delta_{1,d} + O_p(T^{-1})$.

Step 3. Multiplying $H_T(\hat{\boldsymbol\beta})_{ac} - H_{ac} = (H_T(\boldsymbol\beta_0)_{ac} - H_{ac}) + \sum_d R_{acd}\delta_{1,d} + O_p(T^{-1})$ by $(\hat{\boldsymbol\beta} - \boldsymbol\beta_0)_c = \delta_{1,c} + O_p(T^{-1})$, with PH and $\delta_1 = O_p(T^{-1/2})$, all products other than the two leading ones are $O_p(T^{-3/2})$, which is (3.6). This proves (a).

Step 4. With P1 in place of P1r, Step 2 holds with $o_p(T^{-1/2})$ and (3.6) with an $o_p(T^{-1})$ remainder. Sum (3.6) over $c$ and multiply by $T$; the two sides differ by a term tending to zero in probability. Both sides are uniformly integrable by P3a and P3b, since the entries of $T\delta_1\delta_1'$ are bounded by $T\|\delta_1\|^2$ and finite sums of uniformly integrable sequences are uniformly integrable; by Kallenberg (1997, Proposition 3.12) their expectations differ by $o(1)$. The right side has expectation $T\tilde C_a$; the left side $T\,\mathbb E[(H_T(\hat{\boldsymbol\beta}) - H)(\hat{\boldsymbol\beta} - \boldsymbol\beta_0)]_a$. This differs from $TC_a$ by at most $\mathbb E\|\sqrt T(H_T(\hat{\boldsymbol\beta}) - H)\|\cdot\sqrt T\|\mathbb E\hat{\boldsymbol\beta} - \boldsymbol\beta_0\|$, which is $O(1)\cdot o(1)$ by P3b and by B7. This proves (b). $\square$

*Lean:* `B3_expansion_remainder`, `B3_expansion_remainder_of_tendsto`, `bounded_scaled_delta1`, `B3_exact_covariance_of_uniformlyIntegrable`.

**B4.** Taking expectations in (1.3), with B2 and the definition of $\tilde C$: $\mathbb E\,\delta_2 = -H^{-1}(\tilde C - v) - \tfrac12 H^{-1}v$. By B3(b), $\tilde C = C + o(T^{-1})$, which gives (3.7). Substituting (3.7) into (3.1) gives (3.8). By B7, $\operatorname{Var}(\hat{\boldsymbol\beta}) - \Sigma = o(T^{-1})$, and $v$ and the trace are linear in $\Sigma$, so the replacement changes (3.8) by $o(T^{-1})$. $\square$

*Lean:* `B4_mean_delta2`, `B4_exact_bias_formula`, `sigma_replacement`.

**B5.** $H$, $R$, $C$ and $v$ are multiplied by $\lambda$ and $\Sigma$ is unchanged, so $H^{-1}(\tfrac12 v - C)$ is unchanged. $\square$

**B6.** $H_T = T^{-1}\sum_t x_tx_t'$ does not involve $\boldsymbol\beta$, so $R_T = 0$ and $v = R\circ\Sigma = 0$, and $C$ in (3.3) reduces to the stated form. A linear $g$ satisfies G2 with $L_g = 0$ and has $\nabla^2 g = 0$, so (3.8) of B4 becomes (3.8a). $\square$

**B7.** By (1.1), $\sqrt T(\hat{\boldsymbol\beta} - \boldsymbol\beta_0) - \sqrt T\delta_1 \to 0$ in probability. By P3a and Vitali, $T\,\mathbb E[(\hat{\boldsymbol\beta} - \boldsymbol\beta_0)(\hat{\boldsymbol\beta} - \boldsymbol\beta_0)'] - T\,\mathbb E[\delta_1\delta_1'] \to 0$ and $\sqrt T(\mathbb E\hat{\boldsymbol\beta} - \boldsymbol\beta_0) - \sqrt T\,\mathbb E\delta_1 \to 0$. With $\mathbb E\,\delta_1 = 0$, $(\mathbb E\hat{\boldsymbol\beta} - \boldsymbol\beta_0)(\mathbb E\hat{\boldsymbol\beta} - \boldsymbol\beta_0)' = o(T^{-1})$, and $\operatorname{Var}(\hat{\boldsymbol\beta})$, the second-moment matrix minus this product, is $\Sigma + o(T^{-1})$. $\square$

*Lean:* `B7_variance_of_uniformlyIntegrable`, `B7_mean_tendsto_zero_of_uniformlyIntegrable`.

**B8.** Step 1. $F = \sum_k \phi_k(\boldsymbol\beta, H, R)\,m_k$ with $m = (C, \Sigma)$, and the $\phi_k$ are continuous at $(\boldsymbol\beta_0, H, R)$ by L4 and G3.

Step 2. By S1 and S2 the reference runs are i.i.d. copies of an MCS run, so $\hat C$ and $\hat\Sigma$ are unbiased for $C$ and $\operatorname{Var}(\hat{\boldsymbol\beta})$. Under P5, with the second moments of $\sqrt T(\hat{\boldsymbol\beta} - \boldsymbol\beta_0)$ bounded by P3a, $T(\hat C - C)$ and $T(\hat\Sigma - \operatorname{Var}\hat{\boldsymbol\beta})$ have variance $O(M^{-1})$ uniformly in $T$ (Chebyshev for the mean of the products, Markov for the product of the two sample means). With the coefficients at $(\boldsymbol\beta_0, H, R)$ they form $B_{T,M}$.

Step 3. $\mathbb E|\bar{\boldsymbol\beta} - \boldsymbol\beta_0| \le \mathbb E|\hat{\boldsymbol\beta} - \boldsymbol\beta_0| \to 0$ for every $M$ (P3a), and likewise $\mathbb E\|\hat H - H\| \to 0$ (P3b) and $\mathbb E\|\hat R - R\| \to 0$: $R_T(\hat{\boldsymbol\beta}) \to R$ in probability by L5, L2 and P1, and P4 with Vitali gives convergence in mean. So $(\bar{\boldsymbol\beta}, \hat H, \hat R)$ converges in probability uniformly in $M$, and so does $\phi(\bar{\boldsymbol\beta}, \hat H, \hat R)$. Its error multiplies $Tm$, bounded, plus $T(\hat m - m)$, uniformly $O_p(1)$: an $o_p(1)$ term uniformly in $M$, put in $A_{T,M}$.

Step 4. $T(F(\boldsymbol\beta_0, H, R, C, \operatorname{Var}\hat{\boldsymbol\beta}) - b) \to 0$ by B4; this deterministic term also goes in $A_{T,M}$. $\square$

*Lean:* `B8_plugin`, `Fplug_linear`, `phiPlug_continuousAt`, `sample_cov_rootM_of_second_moments`, `sample_cov_rootM_Chat`, `sample_cov_rootM_Sigmahat`, `second_moment_of_P3a`, `sample_mean_uniformlyToZero`, `uniformlyConsistent_pi`, `hyp2_beta`, `hyp2_H`, `hyp2_R`, `hyp2_sample_mean`, `P4_tendsto_of_P1`.

**DB1.** The $j$-th element of a block with uniform starting point $I$ on the circle is $Y_{I + j - 1 \bmod n_0}$, which is uniform on $\{Y_1, \dots, Y_{n_0}\}$. Each of the $n_0$ kept positions is filled by $Y_t$ with probability $1/n_0$, so $\mathbb E^*[W_{b,tt}] = 1$; off-diagonal entries are zero by construction. $\square$

**DB2.** By W1 and W2, $\mathbb E^*[\sum_t W_{b,tt}q_t(\hat{\boldsymbol\beta}_d)] = \sum_t q_t(\hat{\boldsymbol\beta}_d) = 0$, so $\mathbb E^*[L^*_b] = \hat{\boldsymbol\beta}_d$ and the subtracted term in (4.2) has bootstrap mean zero, which gives (4.3). For OLS with a linear $g$, $L^*_b = \hat{\boldsymbol\beta}_d + (X'X)^{-1}X'W_bu$ with $u = y - X\hat{\boldsymbol\beta}_d$, and by $A^{-1} - B^{-1} = -A^{-1}(A - B)B^{-1}$ the summand of (4.2) is exactly

$$g(\hat{\boldsymbol\beta}^*_b) - g(L^*_b) = -\nabla g'\left(\frac{X'W_bX}{n_0}\right)^{-1}\frac{X'W_bX - X'X}{n_0}\left(L^*_b - \hat{\boldsymbol\beta}_d\right) \tag{4.4}$$

The plain summand is $\nabla g'(L^*_b - \hat{\boldsymbol\beta}_d) + (4.4)$, and its first term has bootstrap mean zero. Under W3, (4.4) has second moment at most $K/n_0^2$, so the plain summand has second moment at least $(\sqrt{c_0/n_0} - \sqrt K/n_0)^2$ and mean at most $\sqrt K/n_0$ in absolute value; its variance is therefore at least $c_0/(8n_0)$ for large $n_0$, while the variance of (4.4) is at most $K/n_0^2$. The ratio is at most $(8K/c_0)/n_0$. $\square$

*Lean:* `DB2_summand_orders`, `DB2_variance_ratio`.

**DB3.** $q_t(\hat{\boldsymbol\beta}_d) = x_t(x_t'\hat{\boldsymbol\beta}_d - y_t) = -x_tu_t$ and $\nabla q_t = x_tx_t'$, so $\hat H_d = X'X/n_0$ and (4.1) gives $L^*_b = \hat{\boldsymbol\beta}_d + (X'X)^{-1}X'W_bu$. The bootstrap normal equations $\sum_t W_{b,tt}x_t(x_t'\hat{\boldsymbol\beta}^*_b - y_t) = 0$ are $X'W_bX\hat{\boldsymbol\beta}^*_b = X'W_by$. $\square$

**DB4.** Lahiri (2003, Theorems 5.1–5.2) give the stated bias and variance for both estimators under L7. The target bias and variance are both of order $n_d^{-1}$; dividing gives the relative orders. The theorems apply to smooth functions of sample means, and L7 assumes $g \circ \hat{\boldsymbol\beta}_d$ is one. $\square$

**DB5.** By DB4, with unit constants, $\ell^{-1} = (\ell/n_d)^{1/2}$ gives $\ell = n_d^{1/3}$, which is $5.7$ for $n_d = 188$; at $\ell = 5$ and $\ell = 6$ the two relative errors are $0.20$ and $0.16$, and $0.17$ and $0.18$. Minimising $\ell^{-2} + \ell/n_d$ instead gives $\ell = (2n_d)^{1/3}$, of the same order. $\square$

## Part 4. Sufficient conditions for our assumptions

No proposition uses these conditions. Each implies the assumption named, for some $\varepsilon > 0$.

- P1r, hence P1: the autocovariances of $\nabla^2 q_t(\boldsymbol\beta_0)$ are summable (Chebyshev; Lean `P1_of_summable_autocovariances`, `P1_of_rate`).
- PH: $\sup_T\mathbb E\|\sqrt T(H_T(\boldsymbol\beta_0) - H)\|^{2+\varepsilon} < \infty$ (Markov).
- P3a: $\sup_T\mathbb E\|\sqrt T s_T(\boldsymbol\beta_0)\|^{2+\varepsilon} < \infty$ and $\sup_T\mathbb E\|\sqrt T(\hat{\boldsymbol\beta} - \boldsymbol\beta_0)\|^{2+\varepsilon} < \infty$ (de la Vallée-Poussin, since $\sqrt T\delta_1 = -H^{-1}\sqrt T s_T(\boldsymbol\beta_0)$). By Yokoyama (1980, Theorem 1) with $r = 2 + \varepsilon$, the first holds if the process is strong mixing with coefficients $\alpha(i)$, the components of $q_t(\boldsymbol\beta_0)$ have finite moments of order $2 + \varepsilon + \delta$ for some $\delta > 0$, and $\sum_{i\ge0}(i+1)^{\varepsilon/2}\alpha(i)^{\delta/(2+\varepsilon+\delta)} < \infty$.
- P3b: the bounds for P3a together with $\sup_T\mathbb E\|\sqrt T(H_T(\hat{\boldsymbol\beta}) - H)\|^{2+\varepsilon} < \infty$ and $\sup_T\mathbb E\|\sqrt T(H_T(\boldsymbol\beta_0) - H)\|^{2+\varepsilon} < \infty$ (Hölder: each product is bounded in $L^{1+\varepsilon/2}$).
- P3c: $\sup_T T^{3/2}\,\mathbb E|\rho_T| < \infty$. For OLS with a linear $g$, bounded $\mathbb E\|H_T^{-1}\|^3$, $\mathbb E\|\sqrt T(H_T - H)\|^6$ and $\mathbb E\|\sqrt T s_T(\boldsymbol\beta_0)\|^3$ suffice: for least squares $\hat{\boldsymbol\beta} - \boldsymbol\beta_0 = -H_T^{-1}s_T(\boldsymbol\beta_0)$, so $\rho_T = -\nabla g'H_T^{-1}(H_T - H)H^{-1}(H_T - H)H^{-1}s_T(\boldsymbol\beta_0)$ exactly, and $xyz \le (x^3 + y^3 + z^3)/3$ gives

$$T^{3/2}\,\mathbb E|\rho_T| \le \|\nabla g\|\,\|H^{-1}\|^2\,\frac{\mathbb E\|H_T^{-1}\|^3 + \mathbb E\|\sqrt T(H_T - H)\|^6 + \mathbb E\|\sqrt T s_T(\boldsymbol\beta_0)\|^3}{3} \tag{5.1}$$

(Lean `B1_ols_remainder`, `B1_ols_remainder_moment`).
- P5: $\sup_T\mathbb E\|\sqrt T(\hat{\boldsymbol\beta} - \boldsymbol\beta_0)\|^4 < \infty$ and $\sup_T\mathbb E\|\sqrt T(H_T(\hat{\boldsymbol\beta}) - H)\|^4 < \infty$ (Cauchy–Schwarz; Lean `sample_cov_rootM`, `second_moments_of_fourth`).
- G2: $g$ three times continuously differentiable near $\boldsymbol\beta_0$, or twice differentiable with a Lipschitz second derivative.
- L1: the simulated process is strictly stationary from $t = 0$.
- W1: the circular or the stationary block bootstrap (DB1).

## References

Bao, Y. and Ullah, A. (2007). The second-order bias and mean squared error of estimators in time-series models. *Journal of Econometrics* 140(2), 650–669. doi:10.1016/j.jeconom.2006.07.007.

Rilstone, P., Srivastava, V. K. and Ullah, A. (1996). The second-order bias and mean squared error of nonlinear estimators. *Journal of Econometrics* 75(2), 369–395. doi:10.1016/0304-4076(96)89457-7.

Kallenberg, O. (1997). *Foundations of Modern Probability*. Springer, New York.

Lahiri, S. N. (2003). *Resampling Methods for Dependent Data*. Springer, New York. doi:10.1007/978-1-4757-3803-2.

Seri, R., Martinoli, M., Secchi, D. and Centorrino, S. (2021). Model calibration and validation via confidence sets. *Econometrics and Statistics* 20, 62–86.

Yokoyama, R. (1980). Moment bounds for stationary mixing sequences. *Zeitschrift für Wahrscheinlichkeitstheorie und verwandte Gebiete* 52(1), 45–57. doi:10.1007/BF00534186.
