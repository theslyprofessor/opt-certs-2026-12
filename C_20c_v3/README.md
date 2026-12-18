# Certified Upper Bound on the KLS Constant $C_{20c} < 5.892013$

## Headline Result

For every isotropic log-concave probability measure $\mu$ on $\mathbb{R}^n$ ($n \ge 1$), the Kannan-Lovasz-Simonovits (KLS) isoperimetric constant $C_{20c} = \sup_{n,\mu} \psi(\mu)^{-1}$ (in the normalization of Terence Tao's `teorth/optimizationproblems` constant `20c`) satisfies

$$C_{20c} \le 5.892012018250 < 5.892013 = \frac{5892013}{10^6}.$$

This bound is obtained by certifying three exact rational pillars end-to-end in pure integer and `fractions.Fraction` arithmetic (zero floating-point literals, calls, or math libraries in the verifier AST):

1. **Pillar 1 (Concave Polynomial Cubic-to-Quartic Barrier):** Replaces Hongru Zhao's affine barrier ($J \approx 254{,}200$) with a strictly concave 7-term positive-coefficient rational polynomial $\phi(u) = 1 - \sum_{k} p_k u^k$ at $J = 95{,}000$, certified over 1,215 gap-free dyadic intervals on $[0, 1]$ with piecewise-constant rational $\alpha(u) \in [1/2, 1)$. Taking the exact tangent at $u_0 = 992/1000$ discharges `UniversalCubicQuarticUnitSupport(A, B)` with $A = 24.77385231\ldots$ and $B = 371.08076962\ldots$ (vs. Zhao's $A \approx 31.20$, $B \approx 441.32$).
2. **Pillar 2 ($M = 200$ Weighted Appell Generator and Exact SOS Quadratic-Cap Bellman):** Extends the weighted Appell energy induction head from $M = 48$ to $M = 200$ ($K = 12.08442559\ldots$, $C = 0.25007875\ldots$, finite degrees $d = 2, \dots, 399$ plus a closed-form global quadratic tail for all $d \ge 400$), paired with $N = 208$ exact bivariate sum-of-squares (SOS) quadratic-cap Bellman stage certificates and the exact infinite tail (`WeightedOrbitBellmanTail`). This establishes a new universal isotropic log-concave Poincare constant upper bound:
   $$C_P^{\mathrm{iso}} \le 1 + K q \le 13.782703047480 < 13.782704,$$
   strictly improving Zhao's Lean-verified `KLS14` bound $13.810833$ by $-0.028130$.
3. **Pillar 3 ($K = 29$ Spectral-Weighted Bakry-Ledoux Buser Transfer):** Certifies a 29-atom rational spectral-weight measure at $a = 1/250000$ ($u_{\mathrm{tail}} = 4{,}138{,}377$, verified over 3,292 gap-free adaptive secant-curvature leaves on $[1, u_{\mathrm{tail}}]$), proving $\Phi_w(u) > 1$ for all $u \ge 1$ and
   $$C_{\mathrm{buser}} = \frac{I(w)^2}{\pi} \le 2.518795152417 < 2.5187952,$$
   strictly improving open PR #1114's transfer constant $2.5187953704$.

Combining Pillars 2 and 3 via $C_{20c} \le \sqrt{C_{\mathrm{buser}} \cdot C_P^{\mathrm{iso}}}$ yields $C_{20c} \le 5.892012018250 < 5.892013$.

---

## Comparison Against Live Records and Open PRs

| Source | $C_P^{\mathrm{iso}}$ bound | $C_{\mathrm{buser}}$ bound | Certified $C_{20c}$ upper bound | Improvement of this work |
| :--- | :--- | :--- | :--- | :--- |
| `[Du2026-20c]` | $\le 29619/2000 = 14.8095$ | $\le 2.8162$ (classical/shifted) | $< 6.4581$ | $-0.56609$ |
| `[Iqb2026r]` ($K=5$) | $\le 14.8095$ (`[Du2026-20c]`) | $\le 2.521006$ | $< 6.1103$ | $-0.21829$ |
| Live `constants/20c.md` (`[Tir2026-20c]`, $K=9$) | $\le 13.810833$ (`KLS14`) | $\le 2.51903282$ | $< 5.8983$ | $-0.00629$ |
| Open PR #1056 (`d3lefts`, $K=14$) | $\le 13.810833$ (`KLS14`) | $\le 2.51888$ | $< 5.8981209$ | $-0.00611$ |
| Open PR #1114 ($K=21$) | $\le 13.810833$ (`KLS14`) | $\le 2.5187953704$ | $< 5.8980219$ | $-0.00601$ |
| **This work, Pillar 3 + `KLS14` only ($K=29$)** | $\le 13.810833$ (`KLS14`) | $\le 2.518795152417$ | $\le 5.898021635366$ | (beats PR #1114 on Buser alone) |
| **This work, full 3-pillar bound** | **$\le 13.782703047480$** | **$\le 2.518795152417$** | **$\le 5.892012018250 < 5.892013$** | **New record** |

Additional standalone Pillar 3 corollaries: paired with `[Du2026-20c]` ($C_P^{\mathrm{iso}} \le 29619/2000$), $C_{20c} \le 6.107544253603$; paired with `[BK2026]` ($C_P^{\mathrm{iso}} \le 25$), $C_{20c} \le 7.935356249749$.

Note on the linear spectral Buser barrier: solving the primal-dual pair for the Bakry-Ledoux spectral LP of `[Iqb2026r]` Prop. 4.1 shows $\inf_w I(w) \in [2.8130101856, 2.8130101941]$, so $C_{\mathrm{buser}} \ge 2.5187945175$ for any admissible weight measure. Thus spectral refinement alone cannot reduce $C_{20c}$ below $5.8980209$ when paired with `KLS14`. A structural improvement to $C_P^{\mathrm{iso}}$ (Pillars 1 and 2) was therefore necessary to break below $5.898$.

---

## Mathematical Proof

### Pillar 1: Concave Polynomial Cubic-to-Quartic Barrier

Let $H = 802604693 / 2000000 = 401.3023465$ be the universal raw cubic Appell energy bound certified in Lean 4 by Hongru Zhao (`OriginalCubic4013023465.original_observation_raw4013023465` in `HongruZhao/KLS15`, `lean_14/`): for every admissible isotropic log-concave measure $\mu$ on $\mathbb{R}^n$ and every $f \in L^2(\mu)$,

$$\mathcal{E}_3(\mu, f) \le H \int f^2 \, d\mu.$$

By `RawCubicQuarticTransfer.actual_raw_cubic_quartic_joint_unit_bound`, any `RawCubicQuarticBarrier H J` (extending `GenericVariableBarrierAssembly.ScalarVariableBarrierShape`) consisting of a positive $J > 0$, a function $\phi : [0, 1] \to \mathbb{R}$, and a function $\alpha : [0, 1] \to [1/2, 1)$ satisfying:

1. $\phi \in C([0,1])$, $\phi(0) = 1$, $\phi(u) > 0$, $\phi$ antitone and concave, $\phi$ differentiable with $\phi'(u) < 0$ on $[0, 1]$;
2. for all $u \in [0, 1]$ and all $Z \in [0, 8]$,
   $$\left(-\frac{\phi'(u)}{\phi(u)}\right)\left(\frac{\alpha(u) J}{H} \phi(u) - \left(\frac{44}{1 - \alpha(u)} - 32\right) u - \frac{2 \sqrt{48 Z}}{\sqrt{H}} \sqrt{u}\right) > 29 + \frac{2\left(\sqrt{176 H u} + \sqrt{13824 Z}\right)}{\sqrt{J \phi(u)}},$$

implies that for every admissible $\mu$ and unit-norm $f \in L^2(\mu)$ ($\|f\|_2 = 1$),

$$\mathcal{E}_4(\mu, f) \le J \, \phi\!\left(\frac{\mathcal{E}_3(\mu, f)}{H}\right).$$

**Construction and Exact Certification.** We take $J = 95{,}000$ and the 7-term rational polynomial

$$\phi(u) = 1 - \sum_{k \in \{1, 2, 3, 4, 5, 6, 8\}} p_k u^k, \qquad p_k \in \mathbb{Q}_{>0},$$

stored explicitly in `cert_c20c_v3.json`. Because every $p_k > 0$ and $p_1 > 0$:

- $\phi(0) = 1$, $\phi \in C^\infty([0, 1])$,
- $\phi'(u) = -\sum_k k p_k u^{k-1} < 0$ on $[0, 1]$ (strictly antitone, negative derivative everywhere),
- $\phi''(u) = -\sum_{k \ge 2} k(k-1) p_k u^{k-2} \le 0$ on $[0, 1]$ (concave),
- $\phi(1) = 0.57444017\ldots > 0$, hence $\phi(u) \ge \phi(1) > 0$ on $[0, 1]$.

Note that `ScalarVariableBarrierShape` imposes no continuity requirement on $\alpha(u)$, only $\alpha(u) \in [1/2, 1)$ pointwise. On a contiguous gap-free dyadic partition $0 = u_0 < u_1 < \dots < u_{1215} = 1$, we assign a constant rational $\alpha_i \in [1/2, 1)$ on each subinterval $[u_{i-1}, u_i]$ (using the right-endpoint value at shared nodes, where both adjacent $\alpha$-values satisfy the strict inequality). On $u \in [u_{i-1}, u_i]$ and $Z \in [0, 8]$, monotonicity gives:

- $-\phi'(u) / \phi(u) \ge (-\phi'(u_{i-1})) / \phi(u_{i-1}) > 0$ (since $-\phi'$ is increasing and $\phi$ is decreasing),
- $48 Z \le 384$ and $13824 Z \le 110592$,
- the inner factor on the LHS is bounded below by $\frac{\alpha_i J}{H} \phi(u_i) - \left(\frac{44}{1-\alpha_i} - 32\right) u_i - 2\sqrt{384 u_i / H} > 0$,
- the RHS is bounded above by $29 + 2\left(\sqrt{176 H u_i} + \sqrt{110592}\right) / \sqrt{J \phi(u_i)}$.

The verifier evaluates every square root via exact integer squaring enclosures at fixed-point scale $10^{24}$ (`sqrt_q_enclosure`), certifying a strictly positive margin $\ge 0.01647182$ across all 1,215 intervals.

**Exact Tangent Support.** Since $\phi$ is concave on $[0, 1]$, for every $u \in [0, 1]$ and $u_0 = 992/1000$,

$$\phi(u) \le \phi(u_0) + \phi'(u_0)(u - u_0) = \big(\phi(u_0) - u_0 \phi'(u_0)\big) - \big(-\phi'(u_0)\big) u.$$

Setting $Y = \mathcal{E}_3(\mu, f)/36$, $Z_4 = \mathcal{E}_4(\mu, f)/576$, and $u = 36 Y / H \in [0, 1]$, dividing $\mathcal{E}_4(\mu, f) \le J \phi(u)$ by $576$ yields `UniversalCubicQuarticUnitSupport(A, B)`:

$$Z_4 + A Y \le B, \qquad A = \frac{J (-\phi'(u_0))}{16 H} \approx 24.77385231, \qquad B = \frac{J (\phi(u_0) - u_0 \phi'(u_0))}{576} \approx 371.08076962.$$

---

### Pillar 2: $M = 200$ Weighted Appell Generator and Exact SOS Bellman

#### 2.1 Weighted Energy Budget (`RawCubicQuarticWeightedBudget.ScalarCertificate`)

We instantiate `TriplePositiveEnergyWeightedBudget.Parameters` with head length $M = 200$, rational constants $K = 12.08442559\ldots$, $C = 0.25007875\ldots$, $c > 0$, positive rational arrays $t(2), \dots, t(200)$ ($t(d) = t_{\mathrm{tail}} = t(200)$ for $d \ge 200$), $y(2), \dots, y(200)$ ($y(d) = y_{\mathrm{tail}} = y(200)$ for $d \ge 200$), $\alpha(2), \dots, \alpha(399) \in [0, 1)$ ($\alpha(d) = \alpha_{\mathrm{tail}}$ for $d \ge 400$), and $\zeta(d) \ge 0$ supported on $3 \le d \le 199$, with

$$\theta(d) = \mathbf{1}_{3 \le d \le M}, \qquad \lambda(d) = \mathbf{1}_{2 \le d \le M-1}.$$

Notice that $\lambda(d) = 1 \implies 2 \le d \le M-1 \implies 3 \le d + 1 \le M \implies \theta(d+1) = 1$, discharging `lambda_boundary` identically. The verifier checks all 21 fields of `RawCubicQuarticWeightedBudget.ScalarCertificate`:

- **Exact rational checks:** `K_positive`, `c_positive`, `base_budget` ($2 t(2)/K^2 \le C$), `small_three_budget` ($2 t(2)/K^2 + t(3) H / (36 K^3) \le C$), positivity of $t, y$, bounds on $\alpha \in [0, 1)$ and $\zeta \ge 0$, `zeta_cap` ($r_3(b) \zeta(b) < 1$ where $r_3(b) = \frac{6(3b-2)}{b(b+1)(b+2)}$), `quadratic_payment` at $d=2$, and `terminal_payment` at $3 \le d \le M-1$ (trivial for $d \ge M$ since $\lambda(d) = 0$ and $\alpha(d) \in [0, 1)$).
- **Finite degree generator lower bounds ($5 \le d \le 2M - 1 = 399$):** Using exact rational arithmetic for $\mathrm{incoming}(d)$, $\mathrm{deg\_loss}(d)$, and the recursive `exactCap(b)` triple-creation neighbor term, together with outward-rounded fixed-point upper bounds (scale $10^{24}$) on $\mathrm{rawFirstCost}(d)$ incorporating the exact `TwoRowsHarmonicBudgetParameters.harmonicRatio_first_cost` factor $(1 + (1 - r_3(b))\zeta(b))^{-1}$ on the $a = 3$ row (and omitting $a = 2$ for $3 \le d \le M$ where $\theta(d) = \lambda(d-1) = 1$), the verifier certifies $\mathrm{coefficient}(d) - c \ge +0.00100114 > 0$ for every $d \in \{5, \dots, 399\}$.
- **Closed-form infinite tail ($d \ge 2M = 400$):** Requiring $\alpha(2M-1) \ge \alpha_{\mathrm{tail}}$ gives $\mathrm{incoming}(d) \ge K \alpha_{\mathrm{tail}} d^2$ for all $d \ge 2M$. Since $\theta(d) = \lambda(d-1) = \zeta(d) = 0$, $t(d) = t_{\mathrm{tail}}$, and $y(d) = y_{\mathrm{tail}}$ for $d \ge 2M$:
  - Both branches of $\mathrm{deg\_loss}(d)$ satisfy
    $$b_1(d) = \left(\frac{4}{1-\alpha_{\mathrm{tail}}} - 2\right)d^2 + \left(\frac{8}{3(1-\alpha_{\mathrm{tail}})} - \frac{14}{3}\right)d - \frac{8 \alpha_{\mathrm{tail}}}{3(1-\alpha_{\mathrm{tail}})}\frac{d}{d-1} \le \left(\frac{4}{1-\alpha_{\mathrm{tail}}} - 2\right)d^2 + \left(\frac{8}{3(1-\alpha_{\mathrm{tail}})} - \frac{14}{3}\right)d,$$
    and $b_2(d) = \left(\frac{4}{1-\alpha_{\mathrm{tail}}} - 2\right)d^2 + \left(\frac{8}{3(1-\alpha_{\mathrm{tail}})} - 6\right)d$, which has the same $d^2$ term and strictly smaller linear term ($-6 < -14/3$). Thus $\mathrm{deg\_loss}(d) \le \left(\frac{4}{1-\alpha_{\mathrm{tail}}} - 2\right)d^2 + \left(\frac{8}{3(1-\alpha_{\mathrm{tail}})} - \frac{11}{3}\right)d$.
  - By `PositiveEnergyWeightTailPrefix.firstCost_tail` (with $B = M = 200$, applicable for $d \ge M + B - 2 = 398$),
    $$\mathrm{rawFirstCost}(d) = \frac{y_{\mathrm{tail}}}{t_{\mathrm{tail}}} d + F_0, \qquad F_0 = \sum_{b=2}^{M-1}\frac{y(b)}{t(b)} + \sum_{a=2}^{M-1}\frac{y_{\mathrm{tail}}}{t(a)} - (2M - 2)\frac{y_{\mathrm{tail}}}{t_{\mathrm{tail}}}.$$
  - Consequently, for every $d \ge 2M$, $\mathrm{coefficient}(d) - c \ge Q_2 d^2 - Q_1 d - Q_0$ with
    $$Q_2 = K \alpha_{\mathrm{tail}} - \left(\frac{4}{1-\alpha_{\mathrm{tail}}} - 2\right) - \frac{K C}{y_{\mathrm{tail}}}, \qquad Q_1 = \frac{8}{3(1-\alpha_{\mathrm{tail}})} - \frac{11}{3} + \frac{y_{\mathrm{tail}}}{t_{\mathrm{tail}}}, \qquad Q_0 = F_0 + 1 + c.$$
  - The verifier certifies $Q_2 > 0$ and checks the global real quadratic minimum $-Q_0 - Q_1^2 / (4 Q_2) \ge +1508.462478 > 0$, proving $\mathrm{coefficient}(d) > c$ for all $d \ge 2M$ simultaneously.
- **Quartic head margin:** Verifies `head_nonneg` ($c + \mathrm{deg\_loss}(2) + 1 \ge 0$), `fourth_nonneg`, monotonicity of `headBound` in both `cubicCoefficient` and `quarticCoefficient` via $B - A H / 36 > 0$ (since $\max(\mathrm{cub} - \mathrm{qua} \cdot A, 0)\frac{H}{36} + \mathrm{qua} \cdot B = \max(\mathrm{cub}\frac{H}{36} + \mathrm{qua}(B - A\frac{H}{36}), \mathrm{qua} \cdot B)$ has nonnegative slopes in both arguments), and strict margin $c C - \mathrm{headBound}(P, H, A, B) \ge +0.00145848 > 0$.

By `RawCubicQuarticWeightedBudget.actual_weighted_energy_norm_sq_le`, every admissible $\mu$ and unit $f$ satisfies the weighted Appell energy budget $\sum_{d=2}^N w_d \mathcal{E}_d(\mu, f) \le C$ for all $N$.

#### 2.2 Exact Bivariate SOS Quadratic-Cap Bellman (`N = 208`)

In the inverse-gradient realization (`QuarticM96MixTrueCapBellman20261020TightOperator`), the normalized adjoint orbit $Z_i$ satisfies $Z_0 = 1$, $Z_{i+1}^2 / Z_i - c_i \le Z_{i+2}$, $\sum_{i=0}^{N-1} w_i c_i \le C$ with $w_i = t(i+2)$ (constant $t_{\mathrm{tail}}$ for $i \ge M - 2 = 198$), and the exact quadratic step cap $c_i \le A_2 Z_i$ where $A_2 = 2 / K^2$. Setting $r_i = Z_{i+1}/Z_i$, $s_i = Z_{i+2}/Z_{i+1}$, and $d_i = c_i / Z_{i+1}$, the cap reads $r_i - s_i \le d_i \le A_2 / r_i$.

We certify $N = 208 \ge M - 2$ exact rational affine value functions $L_i(r) = a_i r + b_i$ with $L_N = (t_{\mathrm{tail}}, -t_{\mathrm{tail}})$ (matching `WeightedOrbitBellmanTail.tail_payment`) and rational multipliers $\mu_i \ge 0$. At every stage $i \in \{0, \dots, 207\}$, we verify $a_i \ge 0$, $a_{i+1} > 0$, $a_i + b_i \le 0$, and an exact global bivariate sum-of-squares certificate proving

$$w_i (r - s) + s (a_{i+1} s + b_{i+1}) \ge a_i r + b_i \qquad \forall\, r \ge 1,\; s \ge 1,\; r - A_2/r \le s \le r:$$

- **Case $\mu_i = 0$ (stay/interior regime):** Verifies $a_i \le w_i$ and $4 a_{i+1} (-b_i) \ge (b_{i+1} - a_i)^2$, so
  $$w_i(r-s) + s(a_{i+1} s + b_{i+1}) - (a_i r + b_i) = (w_i - a_i)(r - s) + \Big(a_{i+1} s^2 + (b_{i+1} - a_i) s - b_i\Big) \ge 0$$
  for all $r \ge s$.
- **Case $\mu_i > 0$ (cap-active regime):** Verifies $\Delta = \mu_i(4 a_{i+1} - \mu_i) > 0$ and the exact $3 \times 3$ positive-semidefinite determinant condition
  $$\Delta (-b_i - \mu_i A_2) \ge a_{i+1} \ell_r^2 + \mu_i \ell_r \ell_s + \mu_i \ell_s^2, \qquad \ell_r = w_i - a_i,\; \ell_s = b_{i+1} - w_i,$$
  which proves that
  $$w_i(r-s) + s(a_{i+1} s + b_{i+1}) - (a_i r + b_i) - \mu_i (r s - r^2 + A_2) \ge 0$$
  for all $(r, s) \in \mathbb{R}^2$. Since $r \ge 1 > 0$ and $s \ge r - A_2/r$ imply $r s - r^2 + A_2 \ge 0$, and $s \ge 1 > 0$ implies $s(a_{i+1} s + b_{i+1}) \le s \max(0, a_{i+1} s + b_{i+1})$, every stage discharges `PositiveFiniteHeadBellman.StageCertificate` (globally in $r \ge 1$ with no upper cutoff needed).

Telescoping via `PositiveFiniteHeadBellman.finite_head_payment` and `WeightedOrbitBellmanTail.tail_payment` gives $Z_1 \max(0, a_0 Z_1 + b_0) \le C$. The verifier checks $q = 1.0577832560\ldots \ge 1$, $a_0 q + b_0 > 0$, and $q(a_0 q + b_0) > C$, which forces $Z_1 \le q$ and hence

$$C_P^{\mathrm{iso}} \le 1 + K q \le 13.782703047480 < 13.782704.$$

---

### Pillar 3: $K = 29$ Spectral-Weighted Bakry-Ledoux Buser Transfer

By `[Iqb2026r]` Proposition 4.1, for any $a > 0$, $w_0 > 1$, and positive pairs $\{(s_k, c_k)\}_{k=1}^K$ such that the spectral test function

$$\Phi_w(u) = w_0 \big(1 - e^{-a u}\big) + \sum_{k=1}^K c_k u e^{-s_k u}$$

satisfies $\Phi_w(u) \ge 1$ for all $u \ge 1$, the isotropic log-concave KLS and Poincare constants obey $C_{20c} \le \sqrt{C_{\mathrm{buser}} \cdot C_P^{\mathrm{iso}}}$ with

$$I(w) = 2 w_0 \sqrt{a} + \sum_{k=1}^K \frac{c_k}{\sqrt{s_k}}, \qquad C_{\mathrm{buser}} = \frac{I(w)^2}{\pi}.$$

We certify a $K = 29$ rational certificate at $a = 1/250000$, $w_0 > 1 + 6 \times 10^{-8}$, and $u_{\mathrm{tail}} = 4{,}138{,}377$:

1. **Pure-integer exponential and $\pi$ enclosures:** All exponentials $e^{-x}$ are bracketed at fixed-point scale $10^{36}$ (internal $10^{42}$) via argument halving to $y \le 1/2$, a 36-term alternating Taylor bracket, and outward-rounded repeated squaring; for $x \ge 90$, $e^3 > 601/30 > 20$ gives $e^{90} > 20^{30} > 10^{39} > 10^{36}$, certifying $e^{-x} \in [0, 10^{-36}]$. The constant $\pi$ is enclosed to 15+ digits via exact rational Machin series $\pi/4 = 4 \arctan(1/5) - \arctan(1/239)$.
2. **Tail ($u \ge u_{\mathrm{tail}}$):** Since $w_0(1 - e^{-a u})$ is increasing and all atom terms are positive, certifying $w_0(1 - e^{-a u_{\mathrm{tail}}}) \ge 1.000000015 > 1$ proves $\Phi_w(u) > 1$ for all $u \ge u_{\mathrm{tail}}$.
3. **Compact region ($u \in [1, u_{\mathrm{tail}}]$):** By `[Iqb2026r]` Lemma 4.2, on any subinterval $[L, R]$,
   $$\Phi_w''(u) = -w_0 a^2 e^{-a u} + \sum_{k=1}^K c_k s_k (s_k u - 2) e^{-s_k u} \le M(L, R) := \sum_{s_k R > 2} c_k s_k (s_k R - 2) e^{-s_k L},$$
   so $\min_{u \in [L, R]} \Phi_w(u) \ge \min(\Phi_w(L), \Phi_w(R)) - \frac{(R - L)^2}{8} M(L, R)$. Adaptive bisection verifies gap-free coverage of $[1, u_{\mathrm{tail}}]$ across 3,292 leaves with $\min \Phi_w \ge 1 + 10^{-12} > 1$.
4. **Transfer constant:** Exact integer squaring enclosures of $\sqrt{a}$ and $1/\sqrt{s_k}$ at scale $10^{24}$ certify $I(w) \le 2.813010548635$ and $C_{\mathrm{buser}} = I(w)^2 / \pi \le 2.518795152417$.

---

## Gate 4 Audit: External Theorem Alignment

Every external theorem invoked in Pillars 1 and 2 is aligned symbol-for-symbol against Hongru Zhao's Lean 4 repository `HongruZhao/KLS15` (`lean_14/`, Zenodo v3.0.0 `doi:10.5281/zenodo.23516248`):

| External Declaration | Exact Hypotheses Checked by `verify_c20c_v3.py` |
| :--- | :--- |
| `OriginalCubic4013023465.original_observation_raw4013023465` | Fixes $H = 802604693/2000000$ verbatim (`require(H_raw == Q(802604693, 2000000))`). |
| `GenericVariableBarrierAssembly.ScalarVariableBarrierShape` | All 10 fields discharged by positive-coefficient polynomial $\phi(u) = 1 - \sum p_k u^k$ with $p_1 > 0$, $\phi(1) > 0$, and rational $\alpha_i \in [1/2, 1)$. |
| `RawCubicQuarticTransfer.RawCubicQuarticBarrier` & `actual_raw_cubic_quartic_joint_unit_bound` | `alpha_ge_half` and `criterion` verified over all $u \in [0, 1]$ (1,215 gap-free intervals) and worst-case $Z \in [0, 8]$ (`48*8 = 384`, `13824*8 = 110592`). |
| `RawCubicQuarticWeightedBudget.ScalarCertificate` & `actual_weighted_energy_norm_sq_le` | All 21 fields verified (`d = 2..399` explicitly, `d >= 400` globally via `PositiveEnergyWeightTailPrefix.firstCost_tail`, `TwoRowsHarmonicBudgetParameters.harmonicRatio_first_cost`, and `RawCubicQuarticWeightedHead.headBound`). |
| `PositiveFiniteHeadBellman.StageCertificate`, `ExactQuadraticCapBellmanCertificates.transition_payment_of_exact_cap`, `WeightedOrbitBellmanTail.tail_payment` | All $N = 208 \ge M - 2$ stages verified globally on $r \ge 1, s \ge 1, r - A_2/r \le s \le r$ via exact rational bivariate SOS identities, terminal line $(t_{\mathrm{tail}}, -t_{\mathrm{tail}})$, and initial contradiction $q(a_0 q + b_0) > C$. |
| `[Iqb2026r]` Prop. 4.1 & Lemma 4.2 | Exact spectral weight positivity, tail dominance at $u_{\mathrm{tail}}$, gap-free curvature-penalized secant bisection on $[1, u_{\mathrm{tail}}]$, and exact rational $I(w)^2/\pi$ enclosure. |

---

## Standalone Verification and Negative Controls

Replay the full certification (including self AST audit and all 10 planted-error negative controls) using pure Python 3 stdlib only:

```bash
python3 -W error verify_c20c_v3.py
```

- **AST Audit:** `0` float/complex literals, `0` `float`/`complex`/`round` calls, `0` forbidden math/numeric imports, `0` `assert` statements, `0` raw-int `/` divisions.
- **Certificate:** `cert_c20c_v3.json` (64,554 bytes, SHA-256 `13bf04fb6f1e395dd8c6d373e6815ff51599124bfe6e61398dcba470d1a44e61`).
- **Negative Controls (10/10 refused):**
  1. `NC1_pillar1_weaken_J`: lowers $J$ by $2000$ (barrier criterion fails).
  2. `NC2_pillar1_partition_gap`: deletes a dyadic interval (gap check fails).
  3. `NC3_pillar1_alpha_lt_half`: sets $\alpha < 1/2$ (domain check fails).
  4. `NC4_pillar1_tampered_B_support`: perturbs tangent constant $B$ (exact tangent identity fails).
  5. `NC5_pillar2_overtight_K`: lowers $K$ by $0.01$ (generator/budget fails).
  6. `NC6_pillar2_overtight_bellman_q`: lowers $q$ by $0.001$ (initial contradiction fails).
  7. `NC7_pillar2_tampered_bellman_SOS`: perturbs stage-10 intercept (bivariate SOS fails).
  8. `NC8_pillar3_corrupted_spectral_atom`: reduces top atom weight by 10% ($\Phi_w(1) < 1$ fails).
  9. `NC9_pillar3_insufficient_u_tail`: halves $u_{\mathrm{tail}}$ (tail check fails).
  10. `NC10_overtight_headline_target`: tests impossible target $C_{20c} < 5.89201$ (headline check fails).
