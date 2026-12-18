# World-Record Lower Bound on the $K_7$ Ramsey Multiplicity Constant $C_{89d}$

## Main Result

We prove the self-contained, computer-verified lower bound on Terence Tao's `optimizationproblems` constant $C_{89d}$ (the Ramsey multiplicity constant of $K_7$, i.e., $C_{89d} = \lim_{n \to \infty} \min_{G \in \mathcal{G}_n} (k_7(G) + k_7(\bar{G})) / \binom{n}{7}$):

$$C_{89d} \ge \frac{93959}{12500000000000} = 7.51672 \times 10^{-9}.$$

This improves the previous live world record (`[NW2026-89dH]`, $5.3040773849 \times 10^{-9}$, which coupled degree variance onto Eriksson's $N = 7$ certificates while assuming Pinho's external $N = 8$ $K_6$ bound `[Pin89c]`) by **+41.72%**, and improves the best prior self-contained $N = 7$ bound (`[Eri89d2026]`, $4.7282007 \times 10^{-9}$) by **+58.98%**.

Our proof is **100% self-contained on $N = 7$** (1,044 unlabeled graphs, 39 flag algebra types) and relies on **zero external assumptions**. The entire proof (two exact integer sum-of-squares flag algebra certificates plus a 21-piece exact rational Bernstein cascade) is packaged in `c89d_v2_cert.json.gz` (186.9 KB) and independently verified from scratch in pure Python standard library with zero floating-point arithmetic by `verify_c89d_v2.py`.

| Bound | Source | Value | External Dependencies | Gain vs. Prior Record |
| :--- | :--- | :--- | :--- | :--- |
| Prior pure $N=7$ LB | `[Eri89d2026]` | $4.7282007 \times 10^{-9}$ | None | baseline |
| Prior $N=7$ + $N=8$ LB | `[Eri89d2026]` + `[Pin89c]` | $5.2948735 \times 10^{-9}$ | `[Pin89c]` ($N=8$) | baseline |
| Prior live world record LB | `[NW2026-89dH]` | $5.3040773849 \times 10^{-9}$ | `[Eri89d2026]`, `[Pin89c]` | baseline |
| **This work (pure $N=7$)** | **`C_89d_v2`** | **$93959 / 12500000000000 = 7.51672 \times 10^{-9}$** | **None (100% self-contained)** | **+41.72%** |

(Remark: we also independently confirmed via second-order Hessian analysis that the live upper bound `[Pinho2026]` = $0.661372438711 \cdot 2^{-20}$ is a strict local minimum across all vertex weights and $y$-edge perturbations, motivating the focus on the lower bound.)

---

## Proof Overview

The breakthrough combines three elementary, airtight analytic ingredients with two exact $N = 7$ flag algebra certificates:

1. **Multiplicity-7 Edge-Neighborhood Decomposition (Lemma 1):** For a monochromatic $K_7$ and an auxiliary vertex $y$, the event that $y$ has exactly one red neighbor in a red $K_7$ occurs with combinatorial multiplicity 7, disjointly from having zero red neighbors and compatible with the linear degree weight $r/7$. Summing red and blue puts **$7 R_6 + B_6$** (rather than $R_6 + B_6$) on the mixed common neighborhood $U(x, y) = N_R(x) \cap N_B(y)$, boosting the $N = 7$ inner flag algebra value by +22.8% from $2.5987 \times 10^{-5}$ to $3.191452 \times 10^{-5}$.
2. **Inner $\beta$-Interpolation of $B_7$ (Lemma 2):** Inside each vertex neighborhood $H = N_R(x)$, interpolating between the exact identity $B_7(H) = \mathbb{E}_y[(1 - s(y))^6 B_6(N_B^H(y))]$ and the disjoint-events inequality $B_7(H) \ge \mathbb{E}_y[(1 - s(y))^7 B_6(N_B^H(y)) + s(y)^7 B_7(N_R^H(y))]$ with a per-$t$ weight $\beta \in [0, 1]$ upgrades the neighborhood exponent of $7 R_6 + B_6$ from $(1 - s)^7$ toward $(1 - s)^6$ (effectively a factor of $2$ near $s = 1/2$).
3. **Top-Level Goodman Equality Coupling (Lemma 3):** Using Goodman's exact triangle identity $\mathbb{E}_x[t(x)^2 R_2(N_R(x)) + (1 - t(x))^2 B_2(N_B(x)) - \frac{1}{4} - 3(t(x) - \frac{1}{2})^2] = 0$ with a positive Lagrange multiplier $\eta > 0$ couples the inner red/blue edge densities $R_2(N_R(x))$ and $B_2(N_B(x))$, preventing the $\beta \to 1$ inner extremizer from escaping to $s \to 1$.

---

## Complete Proof

### 1. Reduction to Weighted Graphons

Let $G$ be any 2-edge-coloring of $K_n$ (red = 1, blue = 0), and let $W_G : [0, 1]^2 \to \{0, 1\}$ be its step-graphon on $n$ equal intervals $I_1, \dots, I_n$ of length $1/n$ (with $W_G = 0$ on diagonal blocks $I_i \times I_i$). For any probability space $(X, \mu)$ and symmetric measurable function $W : X \times X \to [0, 1]$, define the red and blue $k$-clique densities:

$$R_k(W, \mu) := \int_{X^k} \prod_{1 \le i < j \le k} W(x_i, x_j)\, d\mu^{\otimes k}, \qquad B_k(W, \mu) := \int_{X^k} \prod_{1 \le i < j \le k} (1 - W(x_i, x_j))\, d\mu^{\otimes k}.$$

When $(v_1, \dots, v_7) \in \{1, \dots, n\}^7$ are drawn uniformly at random, the probability that they are not all distinct is at most $\binom{7}{2}/n = 21/n$. Conditioned on distinctness, they form a uniform 7-subset of $V(G)$, while diagonal blocks have $W_G = 0$ and $1 - W_G = 1$. Hence:

$$\frac{k_7(G) + k_7(\bar{G})}{\binom{n}{7}} \ge R_7(W_G) + B_7(W_G) - \frac{21}{n}.$$

Taking $n \to \infty$, any universal lower bound $R_7(W) + B_7(W) \ge L^*$ valid for all symmetric measurable graphons $W : [0, 1]^2 \to [0, 1]$ implies $C_{89d} \ge L^*$.

For a graphon $W : [0, 1]^2 \to [0, 1]$ and $x, y \in [0, 1]$, define:
- $t(x) := \int_0^1 W(x, y)\,dy \in [0, 1]$ (red degree of $x$),
- $N_R(x)$: the weighted graphon $([0, 1], W, \mu_x^R)$ with $d\mu_x^R(z) = \frac{W(x, z)}{t(x)}\,dz$ (when $t(x) > 0$),
- $N_B(x)$: the weighted graphon $([0, 1], W, \mu_x^B)$ with $d\mu_x^B(z) = \frac{1 - W(x, z)}{1 - t(x)}\,dz$ (when $t(x) < 1$),
- $u(x, y) := \int_0^1 W(x, z)(1 - W(y, z))\,dz$, and $U(x, y)$: the weighted graphon with density $\frac{W(x, z)(1 - W(y, z))}{u(x, y)}\,dz$ (when $u(x, y) > 0$),
- $v(x, y) := u(y, x)$, and $V(x, y) := U(y, x)$.

Notice that for any $x$ with $t(x) > 0$, if $s_x(y) := \int_0^1 W(y, z)\,d\mu_x^R(z)$ denotes the red degree of $y$ inside $H = N_R(x)$, then $1 - s_x(y) = u(x, y) / t(x)$ and the blue neighborhood $N_B^H(y)$ of $y$ inside $H = N_R(x)$ is identically the weighted graphon $U(x, y)$.

---

### 2. Lemma 1: Multiplicity-7 Edge-Neighborhood Decomposition

**Lemma 1.** *For all real numbers $a_1, \dots, a_7 \in [0, 1]$,*

$$\prod_{j=1}^7 (1 - a_j) + \frac{6}{7} \sum_{i=1}^7 a_i \prod_{j \neq i} (1 - a_j) + \frac{1}{7} \sum_{i=1}^7 a_i \le 1.$$

*Proof.* Let $X_1, \dots, X_7$ be independent Bernoulli random variables with $\mathbb{P}(X_i = 1) = a_i$, and let $S = \sum_{i=1}^7 X_i \in \{0, 1, \dots, 7\}$. The left-hand side equals $\mathbb{E}[\mathbf{1}[S = 0] + \frac{6}{7} \mathbf{1}[S = 1] + \frac{S}{7}]$. For every integer $r \in \{0, 1, \dots, 7\}$, the expression $\mathbf{1}[r = 0] + \frac{6}{7} \mathbf{1}[r = 1] + \frac{r}{7}$ takes values $1, 1, \frac{2}{7}, \frac{3}{7}, \frac{4}{7}, \frac{5}{7}, \frac{6}{7}, 1$, all at most $1$. Taking expectations yields the inequality. $\square$

**Corollary 1.** *For every graphon $W : [0, 1]^2 \to [0, 1]$,*

$$R_7(W) + B_7(W) \ge \mathbb{E}_x\Big[ t(x)^7 \mathcal{F}(N_R(x)) + (1 - t(x))^7 \mathcal{F}\big(\overline{N_B(x)}\big) \Big],$$

*where for any weighted graphon $(H, \mu)$ with vertex red-degree $s(y) = \int H(y, z)\,d\mu(z)$,*

$$\mathcal{F}(H) := R_6(H) + B_7(H) + 6\,\mathbb{E}_{y \sim \mu}\Big[ (1 - s(y))^6 R_6(N_B^H(y)) \Big],$$

*and $\bar{H}$ denotes the color-complement $1 - H$.*

*Proof.* Set $a_i = W(y, w_i)$ in Lemma 1, multiply by $\prod_{1 \le i < j \le 7} W(w_i, w_j) \ge 0$, and integrate over $(w_1, \dots, w_7, y) \in [0, 1]^8$. The right-hand side is $R_7(W)$. By permutation symmetry of $w_1, \dots, w_7$:
- Term 1 integrates to $\mathbb{E}_y[(1 - t(y))^7 R_7(N_B(y))]$.
- Term 2 has 7 equal summands; setting $x = w_1$ cancels the $1/7$ factor and yields $6\,\mathbb{E}_{x, y}[W(x, y) u(x, y)^6 R_6(U(x, y))]$.
- Term 3 has 7 equal summands; setting $x = w_1$ and integrating out $y$ yields $\mathbb{E}_x[t(x)^7 R_6(N_R(x))]$.

Thus:

$$R_7(W) \ge \mathbb{E}_x\big[(1 - t(x))^7 R_7(N_B(x)) + t(x)^7 R_6(N_R(x))\big] + 6\,\mathbb{E}_{x, y}\big[W(x, y) u(x, y)^6 R_6(U(x, y))\big].$$

For each $x$ with $t(x) > 0$, substituting $d\mu_x^R(y) = \frac{W(x, y)}{t(x)}\,dy$ and $1 - s_x(y) = \frac{u(x, y)}{t(x)}$ gives:

$$\int_0^1 W(x, y) u(x, y)^6 R_6(U(x, y))\,dy = t(x)^7 \mathbb{E}_{y \in N_R(x)}\Big[(1 - s_x(y))^6 R_6\big(N_B^{N_R(x)}(y)\big)\Big],$$

while at $t(x) = 0$ both sides vanish identically. Applying the color-swapped inequality to $B_7(W)$ and summing completes the proof. $\square$

---

### 3. Lemma 2: Inner $\beta$-Interpolation and Exact $N = 7$ Flag Algebra Bounds

Let $L_{5,7} > 0$ and $L_{6,6}^{(7)} > 0$ be universal lower bounds valid for every weighted graphon $(J, \nu)$:

$$R_5(J, \nu) + B_7(J, \nu) \ge L_{5,7}, \qquad 7 R_6(J, \nu) + B_6(J, \nu) \ge L_{6,6}^{(7)}.$$

We establish both inequalities directly on $N = 7$ via Razborov's flag algebras (using all 1,044 unlabeled graphs on 7 vertices and all 39 types of sizes $t \in \{1, 3, 5\}$ with flag sizes $m = (7 + t)/2 \in \{4, 5, 6\}$). For any weighted graphon $(J, \nu)$, sampling 7 i.i.d. points from $\nu$ and flipping edges independently with probabilities $J(v_i, v_j)$ induces a probability distribution $(p_G)_{G \in \mathcal{G}_7}$ satisfying $\sum_G p_G c(G) = c(J, \nu)$ and $\sum_G p_G \langle A_{\sigma, G}, L_\sigma L_\sigma^T \rangle \ge 0$ for every integer matrix $L_\sigma$. Our exact integer lower-triangular Cholesky certificates (with common denominator $D = 10^9$) certify:

$$L_{5,7} = \frac{14564283}{10^{12}} = 1.4564283 \times 10^{-5} \quad (\text{exact slack } \ge 1.4564283855444 \times 10^{-5}),$$

$$L_{6,6}^{(7)} = \frac{797863}{25 \times 10^9} = 3.191452 \times 10^{-5} \quad (\text{exact slack } \ge 3.1914520721417 \times 10^{-5}).$$

**Lemma 2.** *For every weighted graphon $(H, \mu)$ and every $\beta \in [0, 1]$,*

$$\mathcal{F}(H) \ge \mathbb{E}_{y \sim \mu}\big[ g_\beta(s(y)) \big], \qquad g_\beta(s) := (1 - \beta) L_{5,7} s^7 + L_{6,6}^{(7)} (1 - s)^6 \big(\beta + (1 - \beta)(1 - s)\big).$$

*Proof.* For any $a_1, \dots, a_k \in [0, 1]$, $a_1 + \prod_{j=1}^k (1 - a_j) \le 1$, which implies:
- $R_6(H) \ge \mathbb{E}_y[s(y)^6 R_5(N_R^H(y)) + (1 - s(y))^6 R_6(N_B^H(y))]$,
- $B_7(H) \ge \mathbb{E}_y[(1 - s(y))^7 B_6(N_B^H(y)) + s(y)^7 B_7(N_R^H(y))]$.

We also have the exact vertex-conditioning identity $B_7(H) = \mathbb{E}_y[(1 - s(y))^6 B_6(N_B^H(y))]$. Taking a convex combination with weight $\beta \in [0, 1]$ on the exact identity and $1 - \beta$ on the disjoint-events bound, and adding $R_6(H) + 6\,\mathbb{E}_y[(1 - s(y))^6 R_6(N_B^H(y))]$, yields:

$$\mathcal{F}(H) \ge \mathbb{E}_y\Big[ s^6 \big(R_5(N_R^H) + (1 - \beta) s B_7(N_R^H)\big) + (1 - s)^6 \big(7 R_6(N_B^H) + \gamma B_6(N_B^H)\big) \Big],$$

where $\gamma := \beta + (1 - \beta)(1 - s) \in [0, 1]$. Since $(1 - \beta) s \in [0, 1]$ and $R_5 \ge 0$, we have $R_5 + (1 - \beta) s B_7 \ge (1 - \beta) s (R_5 + B_7) \ge (1 - \beta) s L_{5,7}$. Since $\gamma \in [0, 1]$ and $R_6 \ge 0$, we have $7 R_6 + \gamma B_6 \ge \gamma (7 R_6 + B_6) \ge \gamma L_{6,6}^{(7)}$. Substituting both bounds gives $\mathcal{F}(H) \ge \mathbb{E}_y[g_\beta(s(y))]$. $\square$

---

### 4. Lemma 3: Top-Level Goodman Equality Coupling and Exact Bernstein Certification

For any graphon $W : [0, 1]^2 \to [0, 1]$, the algebraic identity $abc + (1-a)(1-b)(1-c) = 1 - (a+b+c) + (ab+bc+ca)$ integrated over $a = W(x, y), b = W(y, z), c = W(z, x)$ gives Goodman's exact identity:

$$\mathbb{E}_x\Big[ t(x)^2 R_2(N_R(x)) + (1 - t(x))^2 B_2(N_B(x)) - \frac{1}{4} - 3\Big(t(x) - \frac{1}{2}\Big)^2 \Big] = 0.$$

Multiplying by any constant $\eta > 0$ and adding to Corollary 1 yields:

$$R_7(W) + B_7(W) \ge \mathbb{E}_x\Big[ \Psi_1(x) + \Psi_2(x) - \eta\Big(\frac{1}{4} + 3\Big(t(x) - \frac{1}{2}\Big)^2\Big) \Big],$$

where $\Psi_1(x) := t(x)^7 \mathcal{F}(N_R(x)) + \eta t(x)^2 R_2(N_R(x))$ and $\Psi_2(x) := (1 - t(x))^7 \mathcal{F}(\overline{N_B(x)}) + \eta (1 - t(x))^2 B_2(N_B(x))$.

**Quadratic Taylor-Bernstein Lower Bound:** For any fixed $\beta, s_0 \in [0, 1]$, $g_\beta(s)$ is a degree-7 polynomial, so $g_\beta(s) - g_\beta(s_0) - g_\beta'(s_0)(s - s_0) = (s - s_0)^2 Q_{\beta, s_0}(s)$ for an exact degree-5 polynomial $Q_{\beta, s_0}(s)$. Let $C > 0$ be the minimum of the 6 Bernstein coefficients of $Q_{\beta, s_0}$ on $[0, 1]$. Then for all $s \in [0, 1]$, $g_\beta(s) \ge g_\beta(s_0) + g_\beta'(s_0)(s - s_0) + C(s - s_0)^2$. Taking $\mathbb{E}_{y \in H}$ and applying Jensen's inequality $\mathbb{E}[(s(y) - s_0)^2] \ge (R_2(H) - s_0)^2$, we obtain for every weighted graphon $H$:

$$\mathcal{F}(H) \ge g_\beta(s_0) + g_\beta'(s_0)(R_2(H) - s_0) + C (R_2(H) - s_0)^2.$$

Therefore, for any $t \in [a, b]$ with $a > 0$, completing the square in $R_2(N_R(x)) - s_0$ gives:

$$\Psi_1(x) \ge t^7 g_\beta(s_0) + \eta t^2 s_0 - \frac{\big(t^7 g_\beta'(s_0) + \eta t^2\big)^2}{4 C t^7} \ge t^7 g_\beta(s_0) + \eta t^2 s_0 - \frac{\big(t^7 g_\beta'(s_0) + \eta t^2\big)^2}{4 C a^7},$$

which is an exact degree-14 polynomial in $t$. The identical bound holds for $\Psi_2(x)$ with $1 - t$ in place of $t$ and $(1 - b)^7$ in place of $a^7$. On intervals near $t = 0$ (where $a = 0$), we simply use $\Psi_1(x) \ge 0$ (since $\mathcal{F} \ge 0$, $\eta > 0$, $R_2 \ge 0$) and apply the quadratic bound to $\Psi_2(x)$ alone.

Setting $\eta = \frac{15267}{10^{11}}$ and partitioning $[0, 1/2]$ into 21 contiguous rational subintervals (3 in `drop1` mode covering $[0, 31/100]$ and 18 in `quad` mode covering $[31/100, 1/2]$), every Bernstein coefficient of the resulting exact rational polynomial on every subinterval is verified to be at least $7.5167274427622 \times 10^{-9} > \frac{93959}{12500000000000} = 7.51672 \times 10^{-9}$. By red/blue symmetry ($t \leftrightarrow 1 - t$), the exact same bound holds on $[1/2, 1]$, hence pointwise for all $t(x) \in [0, 1]$. Taking $\mathbb{E}_x$ concludes the proof that $C_{89d} \ge \frac{93959}{12500000000000}$. $\square$

---

## Verification

Run the independent pure-Python verifier with all warnings promoted to errors:

```bash
python3 -W error verify_c89d_v2.py
```

The verifier (`verify_c89d_v2.py`) uses only the Python standard library, passes an AST self-audit confirming zero float literals, zero `float()` calls, and zero `assert` statements, and independently checks:
1. Generation of all 1,044 unlabeled graphs on $N = 7$ and exact Burnside completeness ($\sum_{G \in \mathcal{G}_7} 7! / |\mathrm{Aut}(G)| = 2^{21} = 2{,}097{,}152$).
2. Generation of all 39 types ($t \in \{1, 3, 5\}$) and flag product lookup tables from scratch.
3. Exact integer verification of both $N = 7$ sum-of-squares certificates ($L_{5,7}$ and $L_{6,6}^{(7)}$) via exact integer Cholesky Gram products $Q_\sigma = L_\sigma L_\sigma^T$ (automatically PSD by construction).
4. Exact rational polynomial division and Bernstein-basis verification across all 21 subintervals covering $[0, 1/2]$.
5. Seven planted-error negative controls (7/7 cleanly rejected): corrupted `L57` Cholesky entry, corrupted `L667` Cholesky entry, bumped $C_{89d}$ claim, dropped $N = 7$ graph, cascade interval gap, invalid $\beta > 1$, and negative $\eta < 0$.
