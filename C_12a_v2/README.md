# C_12a (Beardwood-Halton-Hammersley Constant): Two-Sided Analytic Refinements

## Certified Result

Conditioned on the same inherited computer-assisted baselines as [Gu2026], [Tir2026-12a], and PR #1051 ([NW2026-12a]) -- namely Kır and Çetin's lower baseline $B_5 \ge 0.66562728386664149$ ([KC2026]) with $(\kappa, a) \in [0.53999, 0.54001] \times [0.07999, 0.08001]$ and Du's strip Bellman upper baseline $g_* = 2085559/2500000 = 0.8342236$ with strip width $W = 49/20$ ([Du2026-12a]) -- we certify the strict two-sided improvement:

- **Lower bound:** $\beta_2 \ge 83221532553 / 125000000000 = 0.665772260424$ (exact dual-engine floor `0.66577226042417`).
  - Gain over live table [Tir2026-12a] (`0.6657537*`): `+0.000018560424` (`+1.856e-5`).
  - Gain over PR #1051 [NW2026-12a] (`0.6657618350*`): `+0.000010425424` (`+1.043e-5`).
- **Upper bound:** $\beta_2 \le 208554806657 / 250000000000 = 0.834219226628$ (exact dual-engine ceiling `0.83421922662773`).
  - Gain over live table [Tir2026-12a] (`0.8342199*`): `-0.000000673372` (`-6.734e-7`).
  - Gain over PR #1051 [NW2026-12a] (`0.834219595447*`): `-0.000000368819` (`-3.688e-7`).

## Summary of New Mathematical Steps

### 1. Lower Bound: Unified Radius- and Shape-Conditioned Exit Layers

Starting from [Gu2026] Sections 1 to 4, for any closed four-point group $G = \{o + r p_i\}_{i=1}^4$ with $m_i = \max_{j \ne i} |p_i - p_j|$, $n_i$ the second-largest within-group distance from $p_i$, $m_G = \max_i m_i \le 2$, and $n_G = \max_i n_i \le 2$:

1. **Unified radius-threshold integral for all $r > 0$ and all layers $s \ge M(r)$.**
   Gu's inequality (4) holds in the sharper pointwise form
   $$\phi_{x_i} + \tau_{x_i} \le \lambda r M(r) + \frac{a}{2}, \qquad M(r) = \max\left\{n_G,\; \frac{\kappa}{\lambda} m_G - \frac{a}{\lambda r}\right\},$$
   for every $r > 0$ (no cutoff at $r_0 \approx 0.5$). For any layer level $s \ge M(r)$, setting threshold $t = \lambda r (s - M(r))$ and star region $W(s) = \tilde{U}(s) \cup C$ with $\tilde{b}(s, e) = \sqrt{(s + h/\lambda)^2 + \kappa/\lambda}$ yields $z_{x_i y} - \tau_{x_i} \ge t$ outside $o + r W(s)$ and $C \subset W(s)$, with excess $|W(s)|/\pi - u(s) \le [(m_G - s)(m_G + s + 2) - \kappa_-/\lambda_+]_+$. Swapping the $r$ and $s$ integrals by Tonelli's theorem gives
   $$\beta_2 \ge B_5 + \int_0^\infty \mathbb{E}_G\left[\mathbf{1}_{\{n_G \le s\}}\, J(R(s), w(s), c_G)\right] ds,$$
   where $R(s) = a_- / ((m_G + s)\kappa_+ - s)$ if $(m_G + s)\kappa_+ - s > 0$, and $R(s) = +\infty$ otherwise.
2. **Radial-shell conditioning in class $k = 2$.**
   Conditioning on the independent interior radii $(r_1, r_2) \in [0, 1]^2$ (density $2r_1\,dr_1 \cdot 2r_2\,dr_2$, partitioned into $20 \times 20$ symmetric shells) breaks Jensen's inequality across disparate shapes, tightens the exclusion disk area via $C \subset (B(A,2) \cup B(B,2)) \cup B(0, 1 + 2\max(r_1, r_2))$, uses the exact Parseval series $E_{AU}(r) = \sum_{n=0}^\infty \binom{1/2}{n}^2 r^{2n}$ and $E_{UV}(r_1, r_2) = r_{\max} E_{AU}(r_{\min}/r_{\max})$, and uses the exact independent circular-cap probability $\mathbb{P}(n_G \le s \mid r_1, r_2) \ge q(r_1, s)\,q(r_2, s)$ with $q(r, s) = 1 - \frac{2}{\pi}\arccos(\mathrm{clamp}((s^2 - 1 - r^2)/(2r), 0, 1))$ for all $s \in [1, 2]$, plus the exact lower bound $w(s) \ge s^2 + \frac{4}{\pi}s + \frac{1}{2} + \frac{\kappa_-}{\lambda_+}$ in conditioned Jensen.
3. **Simplex-and-radius conditioning in class $k = 3$.**
   Mapping the boundary-triple simplex $\{t_1 + t_2 + t_3 = \pi\}$ onto $[0, 1]^2$ via $(t_1, t_2, t_3) = (\pi u(1-v), \pi u v, \pi(1-u))$ gives exact closed-form cell probability masses (verified to sum to $1$). Conditioning on $(u, v, r_U)$ ($16 \times 8$ symmetric triangle cells $\times$ $10$ radial shells) tightens $m_G$, $c_G \le (2 + 4\sqrt{2} m_+)/\pi + m_+^2$, $R(s)$, and the conditional circular-cap probability $\mathbb{P}(n_G \le s \mid t_1, t_2, r_U) \ge (1 - \frac{3}{\pi}\arccos(\mathrm{clamp}((s^2 - 1 - r_U^2)/(2 r_U), -1, 1)))_+$ for all $s \ge d_{(2)} > \sqrt{2}$.
4. **Kummer positive-term incomplete gamma minorant.**
   For $x < 22$, $F_\nu(x) = \frac{x^\nu e^{-x}}{\Gamma(\nu+1)}\sum_{k=0}^\infty \frac{x^k}{(\nu+1)\cdots(\nu+k)}$ has strictly nonnegative terms, giving zero-cancellation lower bounds; for $x \ge 22$, Gu's exact tail bound is used (with $x$ capped at $90$ by monotonicity).

### 2. Upper Bound: Expanded Rectangle, Exact Boundary Terms, Sharp $V_t(b)$, and 1x/2x Overlap Split

Starting from [Gu2026] Sections 6 to 8 on three adjacent strips of width $W = 49/20$:

1. **Expanded parameter box with exact $b = \pm B$ boundary counting.**
   Enlarging $(a, b)$ from $[1, 2] \times [-1, 1]$ to $[a_{\min}, a_{\max}] \times [-B, B] = [17/20, 11/5] \times [-11/10, 11/10]$ with slice $r = 29/20$, interval grid $h_0 = a_{\min} = 17/20$, $F_{\max} = 533/68$, buffer width $\Delta_G = 8$, and cooldown $K_{\mathrm{cool}} = 29$ ($L_{\mathrm{cool}} = 493/20 > 2 F_{\max} + \Delta_G + h_0$) preserves every disjointness and independence property of Gu Section 8.2. For $a \in (a_{\min}, r)$, counting configurations whose unique rightmost feasible point lies on the top or bottom edge $b = \pm B$ (determined by one inserted point $z \in (B, \min(W, B+a))$ with Jacobian $(1 - u^2)/2$, disjoint from all interior extreme points and from $a = r$) adds $\int_{a_{\min}}^r a(U - U^3/3)e^{-V(a, B)}\,da$ with $U = \min(1, (W - B)/a)$.
2. **Exact piecewise envelope $\phi(u)$ and monotone $V_t(b)$ bound for $p_t$.**
   Using $\phi(u) = \min_{a \in [a_{\min}, a_{\max}]} (a^2 + u^2)/(2a)$ and retaining the exact nondecreasing area $V_t(b) = \int_{-W}^W \min(t, \phi(|z - b|))\,dz$ inside the boundary-point integral yields $p_t \le e^{-V_t(0)} + 2\int_0^B e^{-V_t(b)}(\min(t, \phi(W - b)) - a_{\min}/2)_+\,db$, cutting $p_{\mathrm{ub}}$ from `0.00751` to `0.00665` even on the larger box.
3. **1x/2x short-vs-long overlap independence split.**
   In Gu Section 8.1, the three disjoint necessary events for an overlap at $x \in I_j$ with first point $(\xi, z)$ depend only on points with abscissa $\ge \xi - m(z) - F_{\max}$. Whenever $t + m(z) \le \Delta_G$ (where $t = x - \xi$), this region lies inside $[j h_0 - F_{\max} - \Delta_G, \infty)$, which is strictly independent of the current pair $c_j$ ($\mathcal{F}_{(-\infty, j h_0 - F_{\max} - \Delta_G)}$-measurable). Thus short overlaps carry factor $1$ instead of Gu's union-bound factor $2$, while long overlaps ($t + m(z) > \Delta_G$) retain factor $2$. Only the two strips of the active pair require five points in the buffer window, giving $\mathbb{P}(G_j^{(c)}) \ge 1 - 2 e^{-W\Delta_G}\sum_{k=0}^4 (W\Delta_G)^k/k!$.

## Verification

Run the standalone pure-stdlib zero-float verifier:

```bash
python3 -W error /tmp/remote_records/C_12a_v2/verify_c12a_v2.py
```

- Pure Python 3 standard library (`json`, `os`, `sys`, `time` only), zero floats, zero true-division `/` operators.
- Dual independent outward-rounded integer interval engines: `Decimal(10^32)` and `Binary(2^110)`, matching to 14 decimal digits on both bounds.
- Rejects `8/8` adversarial negative controls (4 LB + 4 UB).
- Runtime: ~10.3 seconds.

## Files

- `verify_c12a_v2.py`: standalone zero-float dual-engine verifier and 8-control adversarial test suite.
- `witness_c12a_v2.json`: machine-readable exact rational certificate and parameter witness.
- `README.md`: mathematical summary and verification instructions.
