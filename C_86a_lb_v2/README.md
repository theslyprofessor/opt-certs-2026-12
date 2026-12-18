# Certified Lower Bound for the Schur-Siegel-Smyth Trace Constant (`C_86a >= 1.8022247003`)

## Theorem

Let $\mathcal{A}$ denote the set of totally positive algebraic integers and let

$$C_{86} := \liminf_{\alpha \in \mathcal{A}} \frac{\mathrm{tr}(\alpha)}{\deg(\alpha)}$$

be the Schur-Siegel-Smyth trace constant (`teorth/optimizationproblems` Row `86a`). Then

$$C_{86} \;\ge\; \frac{18022247003}{10000000000} \;=\; 1.8022247003.$$

This strictly improves the best live recorded lower bound `[Son2026g]` (`18022246983 / 10000000000 = 1.8022246983`, 0 open PRs on Row `86a`) by `+20 / 10000000000 = +2.00e-9`, closing more than half of the remaining gap to the continuous 14-polynomial equilibrium limit (`~1.802224701898`) and lying within `5.15e-9` of `[K2026]`'s 128-polynomial family ceiling (`< 1.802224705451`).

## Method: 66-Band Chebyshev-First-Kind Spectral Measure with Exact Pole Balayage

Following the logarithmic-energy auxiliary-function framework of `[Smy84]`, `[OSS25]`, `[Gir2026]`, and `[K2026]`, let $Q_0, \dots, Q_{13} \in \mathbb{Z}[x]$ be the 14 monic primitive totally real auxiliary polynomials (66 isolated real roots $0 = r_0 < r_1 < \dots < r_{65} \approx 4.938968$, with $Q_0(x) = x$) paired with positive rational weights $c_0, \dots, c_{13} > 0$.

Let $g$ be a compactly supported signed measure on $(0, \infty)$ of total mass $s = \int g(x)\,dx > 0$ satisfying the uniform Holder mass bound $|g|([x-r, x+r]) \le K r^{1/2}$ for $0 < r \le 1$, and write $\nu = g/s$, $U_g(x) = \int \log|x - t|\,dg(t)$, and $I(g) = \iint \log|x - t|\,dg(x)\,dg(t)$. Since any zero-mass signed measure $\tau$ has $I(\tau) \le 0$, applying $I(\sigma_\alpha - \nu) \le 0$ to the $\epsilon$-circle-smeared conjugate measure $\sigma_\alpha$ of a totally positive algebraic integer $\alpha$ of degree $d$ (with $\epsilon = 1/d$ and $Q_i(\alpha) \ne 0$ for all $i$) yields

$$\frac{\mathrm{tr}(\alpha)}{d} \;\ge\; \inf_{x > 0} F(x) - \frac{s \log d}{d} - \frac{4 K}{\sqrt{d}},$$

where

$$F(x) := F_0(x) + \frac{I(g)}{s}, \qquad F_0(x) := x - \sum_{i=0}^{13} c_i \log|Q_i(x)| - 2 U_g(x).$$

Thus a strict uniform lower bound $F(x) > \lambda$ for all $x \in (0, \infty)$ implies $C_{86} \ge \lambda$.

### Exact Spectral-Balayage Representation

Rather than discretizing $g$ with thousands of piecewise-linear hat functions (which incur $O(h^2)$ midpoint ripples across the 66 support intervals), we represent $g = \sum_{j=0}^{65} g_j$ directly on 66 disjoint compact bands $[a_j, b_j]$ (with midpoint $m_j = (a_j + b_j)/2$, half-width $r_j = (b_j - a_j)/2$, and $r_j < a_j < b_j < r_{j+1}$ for $j < 65$, $r_{65} < a_{65} < b_{65} < 8$):

$$g_j(t) = \frac{1}{\pi\sqrt{r_j^2 - (t - m_j)^2}} \left(w_{j,0} + 2\sum_{k=1}^{K_j} w_{j,k} T_k\!\left(\frac{t - m_j}{r_j}\right)\right) - \sum_{(r, i) \in \mathcal{P}_j} \frac{c_i}{2}\, b_{r, [a_j, b_j]}(t),$$

where $\mathcal{P}_j$ consists of the 1 or 2 adjacent roots bounding band $j$, and

$$b_{r, [a_j, b_j]}(t) := \frac{\sqrt{(r - a_j)(r - b_j)}}{\pi \, |t - r| \, \sqrt{(t - a_j)(b_j - t)}} \qquad (t \in (a_j, b_j))$$

is the exact probability balayage measure of $\delta_r$ onto $[a_j, b_j]$. Putting $u = (x - m_j)/r_j$ and $\xi(u) = \operatorname{sgn}(u) / (|u| + \sqrt{u^2 - 1})$ for $|u| > 1$, the balayage potential has the exact closed form:

- For $x \in [a_j, b_j]$: $U_{b_{r, [a_j, b_j]}}(x) = \log|x - r| + \log|\xi_r|$. Consequently, $-2(-\frac{c_i}{2}) U_{b_{r, [a_j, b_j]}}(x) = +c_i \log|x - r| + c_i \log|\xi_r|$ cancels the sharpest nearby pole $-c_i \log|x - r|$ identically on $[a_j, b_j]$.
- For $x \notin [a_j, b_j]$: $U_{b_{r, [a_j, b_j]}}(x) = \log\frac{r_j}{2|\xi(u)|} + 2\log|1 - \xi_r \xi(u)|$.

The Chebyshev-first-kind component has the exact closed-form potential $w_{j,0}\log(r_j/2) - 2\sum_{k=1}^{K_j} (w_{j,k}/k) T_k(u)$ inside $[a_j, b_j]$ and $w_{j,0}\log(r_j/(2|\xi(u)|)) - 2\sum_{k=1}^{K_j} (w_{j,k}/k)\xi(u)^k$ outside $[a_j, b_j]$. Both components satisfy $|g_j|([x-r, x+r]) \le K_j r^{1/2}$ uniformly.

### Exact Midpoint-Centered Fubini Energy Lower Bound

To avoid any numerical quadrature for the 2,145 cross-band energy integrals $I(g_j, g_\ell)$, we use the exact Fubini identity obtained by integrating $F_0(x)$ against $g(x)\,dx$:

$$\int F_0(x)\,g(x)\,dx = \int x\,g(x)\,dx - \sum_{i=0}^{13} c_i \sum_{r : Q_i(r) = 0} U_g(r) - 2 I(g).$$

Here:
1. $\int x\,g_j(x)\,dx = m_j w_{j,0} + r_j w_{j,1} - \sum_{(r,i)\in\mathcal{P}_j} \frac{c_i}{2}(m_j + r_j \xi_r)$ is exact in closed form.
2. $\sum_{r : Q_i(r)=0} U_g(r)$ requires only 66 point evaluations of $U_g$.
3. On each band $[a_j, b_j]$, the verifier certifies $L_j \le F_0(x) \le U_j$. Writing $\mu_j = (L_j + U_j)/2$ and $\mathrm{rad}_j = (U_j - L_j)/2$, the triangle inequality gives

$$\int_{a_j}^{b_j} F_0(x)\,g_j(x)\,dx \le \mu_j s_j + \mathrm{rad}_j M_j, \qquad M_j := |w_{j,0}| + 2\sum_{k=1}^{K_j} |w_{j,k}| + \sum_{(r,i)\in\mathcal{P}_j} \frac{c_i}{2} \ge \int_{a_j}^{b_j} |g_j(x)|\,dx,$$

where $s_j = w_{j,0} - \sum_{(r,i)\in\mathcal{P}_j} c_i / 2$ is the exact band mass. Combining with $\mu_0 := \inf_{x > 0} F_0(x)$ yields the exact certified global lower bound

$$F(x) \;\ge\; \mu_0 + \frac{1}{2s}\left(\int x\,g(x)\,dx - \sum_{i=0}^{13} c_i \sum_{r : Q_i(r) = 0} U_g(r) - \sum_{j=0}^{65} (\mu_j s_j + \mathrm{rad}_j M_j)\right) \qquad \forall x \in (0, \infty).$$

## Verification & Reproducibility

Run the standalone, zero-dependency, zero-float verifier:

```bash
python3 -W error verify_c86a_lb_v2.py
```

### Verification Architecture

- **Pure Python standard library only**: `copy`, `fractions`, `json`, `math` (`isqrt`, `gcd` only), `multiprocessing`, `os`, `sys`, `time`.
- **Zero-float AST guarantee**: `0` float literals, `0` `float()` calls, `0` `assert` statements anywhere in the AST.
- **Layer A (exact `int`/`Fraction`)**: verifies all 14 monic primitive distinct polynomials (including $Q_0(x) = x$), positive rational weights, strict sign-change isolating brackets for all 66 real roots (refined to 80-bit intervals by exact integer bisection), strict band ordering and separation from root brackets, positive band masses $s_j > 0$, and right-tail condition $\beta = 2s + \sum c_i \deg(Q_i) < 8$.
- **Layer B (80-bit fixed-point directed-rounding interval arithmetic & Degree-4 Taylor models)**:
  - **Left tail $(0, 1/100]$**: certified $F_0(x) \ge 2.269721448$.
  - **Right tail $[8, \infty)$**: certified strictly increasing lower bound $F_0(x) \ge 2.155452859$.
  - **66 support bands $[a_j, b_j]$**: verified in $\theta$-coordinates ($x = m_j + r_j \cos\theta$, $\theta \in [0, \pi]$) using orthogonal rotation recurrence for $(\cos k\theta, \sin k\theta)$ and exact 5th-order Taylor remainders, with symbolic cancellation of adjacent poles.
  - **67 gaps**: root neighborhoods certified in single interval checks; band-touching gap segments desingularized via $x(s) = b_j + r_j s^2$ (or $a_j - r_j s^2$) so $\sqrt{u^2 - 1} = s\sqrt{2 + s^2}$ is analytic at $s = 0$.
  - **Global result**: `10,784` certified panels, certified global lower bound `1.80222470032840 > 1.8022247003` (strict margin `+2.840e-11`), runtime `15.96s` (`18.01s` total including all 7 negative controls).
- **Layer C (7 planted-error negative controls)**:
  1. `NC1_overclaimed_target` (+1e-8 target) -> rejected
  2. `NC2_missing_x_poly` (remove $Q_0(x)=x$) -> rejected
  3. `NC3_non_primitive_poly` (multiply $Q_1$ by 2) -> rejected
  4. `NC4_invalid_root_bracket` (shift bracket past root) -> rejected
  5. `NC5_tampered_poly_weight` (+1e-5 on $c_0$) -> rejected
  6. `NC6_tampered_band_weight` (-1e-5 on $w_{0,0}$) -> rejected
  7. `NC7_duplicate_poly` (duplicate $Q_0$) -> rejected

## Deliverables & Checksums

| File | Size | SHA-256 |
| --- | --- | --- |
| `cert_c86a_lb_v2.json` | 51,075 bytes | `a0e5e0592c4a4288f5153c358b85198321ebcba6396d829cda5055137044df29` |
| `verify_c86a_lb_v2.py` | 58,727 bytes | `f96d6377e4b3aa399f0f1a346aceaf8ebaf2edc834c97cbf2494c89b56397367` |
| `README.md` | documentation | mathematical proof and replay instructions |

## References

- `[Smy84]` C. J. Smyth, *Totally positive algebraic integers of small trace*, Ann. Inst. Fourier 34 (1984), 1-28.
- `[OSS25]` B. J. Orloski, N. Talebizadeh Sardari, A. Smith, *New lower bounds for the Schur-Siegel-Smyth trace problem*, Math. Comp. 94 (2025), 2005-2040.
- `[Gir2026]` D. N. Giraudin, *A new lower bound for the Schur-Siegel-Smyth trace problem*, arXiv:2609.29298 (2026).
- `[K2026]` W. Kirschenman, *Certified lower bound for the Schur-Siegel-Smyth trace constant (`C_86 >= 1.802224664`)*, 2026.
- `[Son2026g]` Sonny, *Certified lower bound `C_86 >= 18022246983/10000000000 = 1.8022246983`*, 2026.
