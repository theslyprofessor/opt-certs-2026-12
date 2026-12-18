# Certified Upper Bound for Congruent Regular Tetrahedron Packing in $\mathbb{R}^3$ ($C_{102a}$)

## Main Result

Let $T \subset \mathbb{R}^3$ be a solid regular tetrahedron, and let $C_{102a} = \phi_{\mathrm{cong}}(T)$ be the supremum packing density of congruent copies of $T$ (with arbitrary translations and independent rotations, covering lattice, periodic, and aperiodic packings). We establish the certified upper bound:

$$
C_{102a} = \phi_{\mathrm{cong}}(T) \le 1 - 4.91392793 \times 10^{-9} \le 0.999999995086073.
$$

Equivalently, every congruent packing of regular tetrahedra in $\mathbb{R}^3$ has uncovered void fraction at least $4.91392793 \times 10^{-9}$.

| Reference | Upper Bound on $C_{102a}$ | Guaranteed Void Fraction | Improvement Factor |
| :--- | :--- | :--- | :--- |
| Gravel, Elser, Kallus (2011) | $1 - 2.6 \times 10^{-25}$ | $2.6 \times 10^{-25}$ | $1.89 \times 10^{16}\times$ |
| `truth-mines` (Dec 2026) | $1 - 3 \times 10^{-12}$\* | $3 \times 10^{-12}$ | $1{,}637\times$ |
| Xiang (Dec 2026, live `102a.md`) | $1 - 8.42091720 \times 10^{-10}$\* | $8.42091720 \times 10^{-10}$ | $5.835\times$ |
| NIGHTFALL (Dec 2026, PR #1057) | $1 - 1.24424095 \times 10^{-9}$\* | $1.24424095 \times 10^{-9}$ | $3.949\times$ |
| **This work (`C_102a_v2`)** | **$1 - 4.91392793 \times 10^{-9}$** | **$4.91392793 \times 10^{-9}$** | **baseline** |

## Proof Architecture

The proof combines the continuous Fubini edge-charging reduction of Xiang (2026) with two structural improvements to the local ball-packing deficit $\delta_\infty(0, 5)$:

1. **Integer-Partition Adaptive Multi-Radius Dual LP**: Previous bounds (`Xia2026` and `PR #1057`) relaxed the 4 non-host wedges inside $B(p, \rho)$ into a single shared 2D domain $[0, 1] \times [-1, r_{05}]$, allowing fractional multiplicity across $(d, s)$ and forcing $r_{05} \le 0.22$. Here we adaptively partition the unordered tuple of caps and wedges into canonical symmetry-broken boxes (branching every split of a multiplicity-$k$ box into all $k+1$ sub-cases), certifying every leaf by one of four elementary rules:
   - Two-cap spherical exclusion (`2cc`, `2cw`, `2ww`),
   - Monotone volume ceiling (`m`),
   - Single-radius spherical-area infeasibility (`a`),
   - Multi-radius Lagrangian dual certificate (`lp`) over 13 exact dyadic radii $\rho \in \{1, 2, 3, 4, 6, 8, 10, 12, 16, 20, 24, 28, 32\}/32$.
2. **Exact Closed-Form Gradient Mean-Value Enclosure**: Rather than naive corner-monotonicity subdivision (which suffers first-order cancellation loss on $f(d, s) = V(d, -s) - \sum_k \lambda_k A(d/\rho_k, -s/\rho_k)$ and required $6.3 \times 10^6$ boxes in C++), we use the exact partial derivatives of spherical-wedge area and ball-wedge volume:
   $$
   \frac{\partial A}{\partial d_1} = -\frac{\mathrm{ang}_1}{2\pi}, \qquad
   \frac{\partial A}{\partial d_2} = -\frac{\mathrm{ang}_2}{2\pi}, \qquad
   \frac{\partial V}{\partial d_1} = -\frac{3 F_1}{4\pi}, \qquad
   \frac{\partial V}{\partial d_2} = -\frac{3 F_2}{4\pi},
   $$
   where $F_i(d_1, d_2) = R_i^2 \arccos(x_{ei}/R_i) - x_{ei}\sqrt{R_i^2 - x_{ei}^2}$ is the circular-segment cross-section area, which is strictly increasing in $R_i$ and strictly decreasing in $x_{ei}$. Together with exact convexity of $V_{\mathrm{cap}}(d) - \sum_k \lambda_k A_{\mathrm{cap}}(d/\rho_k)$ between adjacent active radii, this cuts total 2D verification nodes across `(2, 3)`, `(1, 4)`, and `(0, 5)` to $113{,}415$ nodes total.

### Theorem Chain

Let $\theta = \arccos(1/3)$, $\alpha = \theta / (2\pi)$, $\omega_0 = (3\theta - \pi)/(4\pi)$, and let $\delta_\infty(c, w)$ denote the infimum uncovered volume fraction in the unit ball $B(0, 1)$ packed by one host dihedral wedge of angle $\theta$ through the origin, at most $c$ half-space caps, and at most $w - 1$ additional dihedral wedges of angle $\theta$ whose interiors avoid the origin.

- **Theorem A (Continuous Fubini Edge-Charging)**: For unit-edge tetrahedra with exact rational parameters $d = 157/1000$, $R_v = 33/800$, and $g_5 = 1256908/10^7$, we verify $2 R_v < d$, $R_{\mathrm{big}} = \sqrt{2/3}\,d - R_v > R_v$, $\alpha + 5 a_{\min}(g_5) > 1$, and $L_{\mathrm{good}} = 6(1 - 2d) - 4(1 - \omega_0) M(R_v, R_{\mathrm{big}}) > 0$. Integrating over all good edge segments with radius $\rho = g_5 \frac{\sqrt{2}}{3} R_v$ and $R_x = \frac{\sqrt{2}}{3}(R_v - \rho)$ yields
  $$
  C_{\mathrm{global}} = \frac{L_{\mathrm{good}} \cdot \frac{4}{3}\pi \rho^3}{M(\rho, R_x) \cdot (\sqrt{2}/12)} \ge 4.09494076 \times 10^{-5}.
  $$
  For any congruent packing (periodic or aperiodic), the boundary layer around $B_R(0)$ contributes $O(R^2)/R^3 \to 0$, giving $1 - \phi_{\mathrm{cong}}(T) \ge \frac{b}{1 + b}$ with $b = C_{\mathrm{global}} \cdot \delta_\infty(0, 5)$.

- **Theorem B1 (Two-Cap Spherical Bound)**: The host lune $L$ of dihedral angle $\theta$ on $S^2$ contains the open spherical cap $B(m, \theta/2)$ centered at its equatorial midpoint $m$. Any two disjoint spherical caps $B(u_1, \alpha_1)$ and $B(u_2, \alpha_2)$ in $S^2 \setminus L$ are pairwise disjoint from $B(m, \theta/2)$, so the spherical triangle perimeter inequality yields
  $$
  (\alpha_1 + \tfrac{\theta}{2}) + (\alpha_2 + \tfrac{\theta}{2}) + (\alpha_1 + \alpha_2) \le \angle(u_1, m) + \angle(u_2, m) + \angle(u_1, u_2) \le 2\pi
  \implies \alpha_1 + \alpha_2 \le \pi - \frac{\theta}{2}.
  $$
  Combining this with the monotonicity of $V_{\mathrm{cap}}(A)/A = 3A - 2A^2$ over 128 bins certifies $\delta_\infty(\infty, 1) \ge 0.16119437$.

- **Theorem B2**: 2D interval branch-and-bound ($975$ nodes) certifies $\delta_\infty(\infty, 2) \ge 7/125 = 0.056$.

- **Theorem B3**: At $r_{23} = 3/4$, Branch 1 gives $(3/4)^3 (7/125) = 0.023625 > 1/50$, and Branch 2 certifies $\delta_\infty(2, 3) \ge 1/50 = 0.020$ over $8{,}981$ leaves ($25{,}120$ 2D MVT nodes).

- **Theorem B4**: At $r_{14} = 5/8$, Branch 1 gives $(5/8)^3 (1/50) = 0.0048828125 > 1/250$, and Branch 2 certifies $\delta_\infty(1, 4) \ge 1/250 = 0.004$ over $523$ leaves ($36{,}070$ 2D MVT nodes).

- **Theorem B5**: At $r_{05} = 5/16$, Branch 1 gives $(5/16)^3 (1/250) = 0.0001220703125 > 3/25000$, and Branch 2 certifies $\delta_\infty(0, 5) \ge 3/25000 = 0.00012$ over $386$ leaves ($52{,}225$ 2D MVT nodes).

- **Final Corollary**:
  $$
  b = C_{\mathrm{global}} \cdot \delta_\infty(0, 5) \ge 4.09494076 \times 10^{-5} \cdot \frac{3}{25000} \implies 1 - \phi_{\mathrm{cong}}(T) \ge \frac{b}{1 + b} \ge 4.91392793 \times 10^{-9}.
  $$

## Verification

All arithmetic in `verify_c102a_v2.py` uses exact Python arbitrary-precision integers scaled by $S = 2^{50}$ with outward-rounded interval arithmetic, exact `math.isqrt`, and Machin/Taylor trigonometric tables with explicit remainder bounds. The verifier uses pure Python stdlib only, contains zero float literals, zero `float()` calls, and zero `assert` statements.

Run:

```bash
python3 -W error verify_c102a_v2.py
```

### Files

- `verify_c102a_v2.py`: Standalone zero-float pure-Python verifier including 8 planted-error negative controls (all 8 must fail).
- `cert_c102a_v2.json`: Exact integer-scaled adaptive partition and dual LP certificate (`1.08 MB`).
- `README.md`: This mathematical specification.
