# Upper Bound on $C_{47\text{a}} = c_2$: $c_2 < 3.5885881$ (v3)

## Summary

We prove a new rigorous upper bound on the weak-type $(1,1)$ constant $c_2$ for the centered Hardy-Littlewood maximal operator over axis-parallel squares in $\mathbb{R}^2$ (`teorth/optimizationproblems` constant `47a`):

$$C_{47\text{a}} = c_2 < \frac{35885881}{10000000} = 3.5885881.$$

This strictly improves upon all prior records:

| Reference | Upper Bound | Margin (v3 minus prior) | Verification Method |
| :--- | :--- | :--- | :--- |
| `[Du2026-47a-UB]` | `3.589013` | `-0.0004249` | Lean 4.36.0 (`n_sup = 132`, 4,489 spline weights) |
| `C_47a_ub_v2` (banked) | `3.5889362` | `-0.0003481` | Pure-integer C2+C3 rescaling of `Du2026` |
| `[NW2026-47a-UB]` (PR #1123) | `3.5886001*` | `-0.0000120` | Bilinear scaling of `Du2026` + Arb verifier |
| **This work (`C_47a_ub_v3`)** | **`3.5885881`** | **New Record** | **100% self-contained pure-integer Python stdlib (C1+C2+C3+C4, 14.2s)** |

Unlike `v2` (which rescaled `Du2026` and inherited C1 and C4 externally), `v3` constructs a new compactly supported kernel (`n_sup = 110`, 3,136 canonical spline weights) via a $C^\infty$ $D_4$-invariant polynomial/envelope scaling field plus smooth coarse $h = 1/16$ bicubic B-spline corrections, and verifies **all four** balayage conditions (C1, C2, C3, C4) from first principles in pure integer arithmetic with zero floating-point literals, zero `float()` calls, zero true-division operators, and zero `assert` statements.

## Mathematical Framework

Following Kirschenman (2026) and Du (2026) (`weakType11_of_kCand_certs`), let $\alpha = 47/40$, $R = 33/20$, and $h = 1/64$, and consider the diamond-axes $\alpha$-stable Levy generator (normalized as in `[Du2026-47a-UB]`):

$$(A_\alpha f)(x, y) = \text{p.v.}\int_{\mathbb{R}} \frac{f(x + t, y) + f(x - t, y) + f(x, y + t) + f(x, y - t) - 4 f(x, y)}{|t|^{1+\alpha}}\,dt.$$

Let $K(x, y) = c_{\text{rad}} \Psi(x, y) + S(x, y)$ be a $D_4$-symmetric kernel where:
- $\Psi(x, y) = \max\bigl((|x| + |y|)^{-\alpha} - R^{-\alpha},\, 0\bigr)$ is the truncated diamond-radial singular kernel, with $c_{\text{rad}} = 180900043 / 10^8$, and
- $S(x, y) = \sum_{|m|+|n| \le 110} c_{m, n}\, B_3(64x - m)\, B_3(64y - n)$ is a $D_4$-symmetric bicubic B-spline with integer-scaled weights $c_{m,n} \in 10^{-8}\mathbb{Z}$ (3,136 canonical weights on $0 \le j \le i$, $i + j \le 110$).

If there exist $\mu > 0$ and $B > 0$ such that:
1. **(C1) Global nonnegativity**: $K(x, y) \ge 0$ for all $(x, y) \in \mathbb{R}^2 \setminus \{0\}$,
2. **(C2) Obstacle lower bound**: $K(x, y) \ge \mu$ for all $0 < |x| + |y| \le 1$,
3. **(C3) Half-mass bound**: $\frac{1}{2\mu} \int_{\mathbb{R}^2} K(x, y)\,dx\,dy < B$,
4. **(C4) Operator positivity**: $(A_\alpha K)(x, y) \ge 0$ for all $(x, y) \in \mathbb{R}^2 \setminus \{0\}$,

then the rescaled kernel $\widetilde{K} = \mu^{-1} K$ satisfies all four balayage barrier conditions with obstacle value $1$, yielding $c_2 < B$.

## Kernel Construction

Near the origin, $(A_\alpha \Psi)(x, y) \sim C_\alpha r^{-2\alpha}$ and $(A_\alpha S)(x, y)$ cancel to 5-7 significant digits, while along the diagonal $y = x$ and axis $y = 0$, non-smooth multipliers in $|x - y|$ or $|y|$ introduce kink artifacts in the fourth finite difference of $S$. We construct $K$ as a feasible point of a verifier-in-the-loop linear program over a $C^\infty$ $D_4$-invariant basis:

$$K = \lambda K_{\text{Du}} + \Delta c_{\text{rad}} \Psi + \sum_{k} w_k \bigl(P_k(S_2, P_4) \cdot S_{\text{Du}}\bigr) + \sum_{5 \le i_c + j_c \le 25} \gamma_{i_c, j_c}\, B_3^{(1/16)}_{i_c, j_c},$$

where $S_2(x, y) = x^2 + y^2$ and $P_4(x, y) = x^2 y^2$ generate the $C^\infty$ $D_4$-invariant polynomial ring (vanishing as $O(r^2)$ at the origin with zero kinks along $y = 0$ or $y = x$), $\Delta c_{\text{rad}} \ge 0$ preserves exact origin positivity, and the $h = 1/16$ cubic B-splines are refined onto the $h = 1/64$ grid via exact 4x cubic B-spline subdivision. Cutting planes are iteratively added from exact continuum C1, C2, and C4 verifiers until all four conditions pass with zero failures (`mu = 100001175 / 10^8`, `bound = 35885881 / 10^7`).

## Pure-Integer Verification Method

The standalone verifier [`verify_c47a_ub_v3.py`](verify_c47a_ub_v3.py) uses only the Python 3 standard library (`base64`, `hashlib`, `json`, `math.gcd`, `pathlib`, `sys`, `time`, `zlib`) and certifies every step in exact arbitrary-precision integer arithmetic:

1. **Fundamental constants (3 ms)**:
   - $C_{47/40} = 4\pi \tan(7\pi/80)\, \Gamma(47/20) / (\Gamma(47/40)\Gamma(87/40)) \ge 42391860581 / 10^{10}$ is certified from scratch via Machin's formula for $\pi$, alternating Taylor bounds for $\sin$, and Stirling's alternating asymptotic series for $\Gamma$ with exact recurrence shift $N = 16$.
   - The 2-point Gauss-Legendre brackets $r_{\text{lo}} = 577350269/10^9 < 1/\sqrt{3} < 577350270/10^9 = r_{\text{hi}}$ are certified via $3 \cdot 577350269^2 < 10^{18} < 3 \cdot 577350270^2$.
   - The singular-endpoint minimax cubic $q_3(u) = (-22 + 741u + 10485u^2 - 1215u^3)/10000$ is certified to satisfy $|u^{73/40} - q_3(u)| \le 23/10000$ on $[0, 1]$ via 128-subinterval convexity (secant upper bound, tangent lower bound) and exact degree-3 Bernstein checks.
   - The radial root certificate `r_root_num / root_scale = 1012598077726682 / 10^15 >= (33/20)^(1/40)` is certified by exact 40th-power integer comparison.

2. **Condition C3 (half-mass)**:
   - Exact $D_4$-orbit-weighted integer sum of all 3,136 canonical spline weights plus the certified radial half-mass $c_{\text{rad}} \frac{47}{33} R^{33/40}$, checked via integer cross-multiplication against $\mu B$.

3. **Condition C2 (obstacle $K \ge \mu$ on $0 < |x| + |y| \le 1$)**:
   - Exact bicubic B-spline monomial expansion combined with the degree-3 Taylor lower bound on $(x+y)^{-47/40}$ (valid since $(1+d)^{-47/40} \ge Q_3(d)$ for $d \in (-1, 1/2]$), certified via exact 4x4 square Bernstein subdivision on all interior cells ($i + j \le 62$) and degree-6 barycentric triangular Bernstein subdivision on all 32 boundary triangles ($i + j = 63$).

4. **Condition C1 (nonnegativity $K \ge 0$ on $|x| + |y| > 1$)**:
   - Outside $i + j \le 112$, $S \equiv 0$ and $\Psi \ge 0$, so $K \equiv 0 \ge 0$ identically.
   - On $63 \le i + j \le 112$, cells with all 16 local spline weights nonnegative pass in $O(1)$; remaining cells are certified via exact bicubic Bernstein positivity with degree-3 Taylor lower bounds on $\Psi$ inside $r < R$.

5. **Condition C4 (operator positivity $A_\alpha K \ge 0$ on $\mathbb{R}^2 \setminus \{0\}$)**:
   - Outside $i + j \le 112$, $K(x, y) = 0$ and $K \ge 0$ globally (by C1 and C2), so $(A_\alpha K)(x, y) \ge 0$ identically.
   - Inside $0 \le j \le i$, $i + j \le 112$:
     - $A_\alpha S$ is evaluated via exact 4th-difference summation by parts, splitting into far terms ($|k-i| \ge 4, k \notin [-3, 3]$, lazy 1x/4x/16x degree-3 Taylor tables) and near terms (degree-3 Taylor for $t_1 > 0$; certified minimax cubic $q_3$ for $t_1 = 0$).
     - For $r < R$, the integral $I(d) = \int_0^\infty (R+s)^{-87/40}(d+s)^{-47/40}\,ds$ and $|I'(d)|$ have completely monotone integrands ($f' < 0$, $f^{(4)} > 0$). On every subinterval $[a, b]$ with midpoint $m$ and half-width $h$, 2-point Gauss-Legendre has positive remainder $+\frac{(b-a)^5}{4320} f^{(4)}(\xi) > 0$; shifting the nodes outward to $m - h r_{\text{lo}} > m - h/\sqrt{3}$ and $m + h r_{\text{hi}} > m + h/\sqrt{3}$ preserves an unconditional lower bound by $f' < 0$, combined with the analytic tail on $[512, \infty)$ and convex linear-tangent lower bounds across each sub-box.
     - For $r > R$ and crossing cells, $A_\alpha \Psi$ is lower-bounded by clustered-near-$R$ Riemann lower sums on $J(x, y) + J(y, x)$ (and $\min(\text{interior}, \text{exterior})$ on crossing cells).
     - The certificate stores a 15 KB zlib-compressed DFS dyadic split-tree (`173,635` bits; `88,441` leaves), which the verifier replays to check exact partition coverage and 4x4 Bernstein positivity at every leaf.

6. **Planted-error negative controls (6/6 rejected)**:
   - `NC1`: C3 bound tightened below exact half-mass / $\mu$.
   - `NC2`: Inflated $\mu$ violating C2 obstacle.
   - `NC3`: Negative tail spline knot violating C1 nonnegativity.
   - `NC4`: Perturbed interior spline knot violating C4 operator positivity.
   - `NC5`: Invalid `r_root_num` below $(33/20)^{1/40}$.
   - `NC6`: Truncated C4 split-tree violating full dyadic coverage.

## Reproduction

```bash
cd /Users/ntiruviluamala/math-wave/records/C_47a_ub_v3
python3 -W error verify_c47a_ub_v3.py
```

Expected output (~14.2s, exit code 0, zero warnings):

```text
CERTIFIED: C_47a = c_2 < 35885881 / 10000000 = 3.5885881
  Certificate SHA-256 : 10695ce18e2e90e24b56499f794646c38827ba7bffb207596328d747a0cbc1ac
  C_(47/40) certified : >= 42391860581 / 10000000000
  C1 + C2 + C3 + C4   : ALL PASSED (C4 leaves verified: 88441)
  Negative controls   : 6/6 REJECTED
  Timing (ms)         : constants=3, verify=14135, nc=48, total=14187
```

## File Manifest and SHA-256 Checksums

- `verify_c47a_ub_v3.py` (51,177 bytes): `99bdbdede49c383ea35cc5efe3087e605db91747b7fd8f02a0d03466dd581f76`
- `c47a_ub_v3_cert.json` (44,751 bytes): `10695ce18e2e90e24b56499f794646c38827ba7bffb207596328d747a0cbc1ac`
- `README.md`: this document.
