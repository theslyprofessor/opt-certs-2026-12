# C_10a (Real Grothendieck Constant K_G^R): Certified Upper Bound (v2)

## Certified Record

- **Constant**: $C_{10} = K_G^{\mathbb{R}}$ (the real Grothendieck constant)
- **New certified upper bound**:
  $$K_G^{\mathbb{R}} < \frac{3559332949}{2000000000} = 1.7796664745$$
  (tighter certified ceiling: $K_G^{\mathbb{R}} < 1.7796664744144$)
- **Certified $W(R)$ lower bound**: $W(R) \ge 0.882635229340822$ (gain $W(R) - W(D) \ge 1.89293133 \times 10^{-7}$)

### Exact Comparison

| Reference | Upper Bound | Strict Gain of C_10a v2 |
| --- | --- | --- |
| Live [NW2026-10a] (published) | $< 1.77966652$* | $> 4.5585 \times 10^{-8}$ |
| Live [NW2026-10a] (exact closure) | $< 1.7796665163754417$* | $> 4.1961 \times 10^{-8}$ |
| Open PR #1068 (piecewise renewal) | $< 1.7796664913$* (exact $1.7796664912076$) | $> 1.6793 \times 10^{-8}$ |
| Open PR #1081 (d3lefts) | $< 1.779666489$* | $> 1.4585 \times 10^{-8}$ |
| **C_10a v2 (this certificate)** | **$< 1.7796664745$* (exact $1.7796664744144$)** | **Record** |

## Method: One-Shot Randomized Rounding Convex Combination

We retain the pinned dimension-4 Fourier kernel $D$ of [Du2026-10a] (`ed68015ea7e6`) and the pinned degree-2403 head coefficient enclosure of [NW2026-10a] (`48ea993beb8a`), and replace multi-round Gaussian continuation renewal (`R = (1-p)D + p(L + CR)`) with a simpler and strictly stronger **one-shot** convex combination:

$$R = (1 - p) D + p L$$

with $d(x) \equiv 0$ (no continuation rounds).

To realize $L(t) = \frac{\pi}{2}\mathbb{E}[a(X)a(Y)]$ as a valid $\{-1, +1\}$ rounding scheme for any odd measurable function $a: \mathbb{R} \to [-1, 1]$:
1. Draw a single standard Gaussian vector $g \sim N(0, I_d)$.
2. For each left vector $u_i$ with projection $X_i = \langle g, u_i \rangle$ and each right vector $v_j$ with projection $Y_j = \langle g, v_j \rangle$, independently output $+1$ with probability $\frac{1 + a(X_i)}{2} \in [0, 1]$ and $-1$ with probability $\frac{1 - a(X_i)}{2} \in [0, 1]$ (and similarly for $v_j$).
3. By conditional independence given $g$, $\mathbb{E}[\varepsilon_i \delta_j \mid g] = a(X_i) a(Y_j)$, so $\mathbb{E}[\varepsilon_i \delta_j] = \mathbb{E}[a(X_i) a(Y_j)] = \frac{2}{\pi} L(\langle u_i, v_j \rangle)$.

Eliminating continuation ($d \equiv 0$) removes the negative continuation-variance penalty $-2x(C(1) - C_0)$ that limited previous renewal schemes. Dantzig-Wolfe column generation over the infinite-dimensional space of all multi-component mixtures of 1D stopping rules $(a^{(m)}, d^{(m)})$ with $|a^{(m)}| + |d^{(m)}| \le 1$ shows that the global optimum satisfies $d \equiv 0$ identically (ceiling $\approx 1.779666474125$). Our 4-parameter piecewise-linear plus single-tail-dip profile achieves within $3 \times 10^{-10}$ of this global optimum:

$$a(x) = \begin{cases} \dfrac{x}{\tau_1}, & 0 \le x < \tau_1, \\ 1, & \tau_1 \le x < \tau_2, \\ v_{\text{dip}}, & \tau_2 \le x < \tau_3, \\ 1, & x \ge \tau_3, \end{cases}$$

with $a(-x) = -a(x)$ and exact rational parameters:
- $\tau_1 = \frac{423}{1000} = 0.423$
- $\tau_2 = \frac{163}{50} = 3.26$
- $\tau_3 = \frac{191}{50} = 3.82$
- $v_{\text{dip}} = \frac{1}{4} = 0.25$
- $p = \frac{77435}{10^{11}} = \frac{15487}{20000000000}$

By Mehler's formula, $L_{2j+1} = \frac{2\pi}{(2j+1)!}\left(\int_0^\infty a(x)\,\mathrm{He}_{2j+1}(x)\,\phi(x)\,dx\right)^2 \ge 0$ and $L(1) = \frac{\pi}{2}\mathbb{E}[a(X)^2]$. For every certified negative odd coefficient $D_{2j+1} \le -A_j < 0$ ($70$ terms for $1 \le j \le 110$, covering $k \le 221$):

$$W(R) \ge (1 - p) W(D) + p (2 L_1 - L(1)) + 2 \sum_{j \in S} \min\!\big((1 - p) A_j,\, p L_{2j+1}\big), \qquad K_G^{\mathbb{R}} \le \frac{\pi}{2 W(R)}.$$

All Hermite moments are evaluated in closed form via integration by parts in 45-digit outward-rounded exact `Fraction` + `math.isqrt` interval arithmetic.

## Verification

Run the standalone zero-dependency, zero-float Python 3 stdlib verifier:

```bash
python3 -W error verify_c10a_v2.py
```

The verifier:
1. Self-checks its own AST for 0 float literals and 0 `float()` calls.
2. Checks SHA-256 hashes of all 4 pinned [Du2026-10a] JSON files (`du_cert/`) and the pinned [NW2026-10a] `head_2403.json` (`nw_cert/head_2403.json`).
3. Cross-checks interval overlap between `head_2403.json` and both Du engines for $k \le 1603$, verifies Du's 2048-panel $C_4$ mean-square bound, and checks the Parseval tail cutoff $\tau_{\text{tail}} = 324531 / 10^{12}$.
4. Certifies $W(R) \ge 0.882635229340822$ and $K_G^{\mathbb{R}} < 1.7796664744144 < 1.7796664745$.
5. Rejects 9/9 planted-error negative controls (tighter claim, understated tail cutoff, $v_{\text{dip}} > 1$, invalid breakpoint order, zero negative coefficients, degraded $W(D)$, invalid $p = 1$, corrupted $c_{11}$, non-positive $\tau_1 = 0$).
6. Completes in ~0.2 seconds with zero warnings.

## SHA-256 Digests

- `verify_c10a_v2.py`: `4988d3a545e2f3369e46c4b30e5881246ff864b14f93eedc8e8071764f0f2f7b`
- `cert_c10a_v2.json`: `0dfa6b98215b7460a7d792f87677ccae827fa128890ced93f86a8d3dfd3102d7`
- `du_cert/c10a_v2_physical.json`: `ed95945a1f314f4424066a6caf28740a63955a14fc618ca657bd3a40361be1b6`
- `du_cert/c10a_v2_eng1_p181.json`: `ee9cca7c93460020d03d04ac35974d4b6fd594800507cbe8d52365233eea21df`
- `du_cert/c10a_v2_eng2_p181.json`: `460999bb417804c055096a4e7caaa1efcc54bb2ac190924d6c18c18ee90e63fe`
- `du_cert/c10a_v2_tail.json`: `97e5cbb5763ee63fc257b5a99d2eef6cd8c28afb6e4d06649d97eec4cc876eb9`
- `nw_cert/head_2403.json`: `0aff6e7075d8783a5cb0f258c6245128c7a503ae8c966ddd85d09faae8657203`
