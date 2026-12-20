# Certified Uniform Lower Bound $C_{22a} \ge \frac{766}{125} = 6.128$

## Theorem

Under the unit tube-radius convention for ropelength $\operatorname{Rop}(K)$ (as in entry `22a` of Terence Tao's `teorth/optimizationproblems`), every nontrivial knot or finite link $K$ with minimal crossing number $C(K)$ satisfies

$$\operatorname{Rop}(K) \ge \frac{766}{125}\,C(K)^{3/4} = 6.128\,C(K)^{3/4}.$$

This improves the live uniform lower bound $C_{22a} \ge \frac{3013}{500} = 6.026$ (`[Tir2026-22a-v2]`) by $+\frac{51}{500} = +0.102$ (a $4.64\times$ larger gain than `v2`'s $+0.022$ over `[VK2026]`'s $6.004$, crossing the $6.10$ barrier cleanly), using no external small-crossing ropelength bounds beyond classical Fary-Milnor / Fenchel ($L \ge 4\pi$).

## Mathematical Mechanism of Improvement

In the Fourier flat-tube / Sherman-Morrison / multi-scale Gaussian convolution virial framework of `[VK2026]` and `[Tir2026-22a-v2]`, any single-package certificate valid for all $R = (3L/4)^{1/3} \ge R_{\min} = 21/10$ yields a uniform crossing-number upper bound

$$4\pi\,C(K) \le g(R) := M R^4 + b R^3 + t R^2 - d + e \exp(-4 s_2 R^2),$$

and hence a uniform ropelength-to-crossing ratio

$$\frac{L}{C(K)^{3/4}} \ge \frac{4}{3}\left(\frac{4\pi}{g(R)/R^4}\right)^{3/4} \qquad \forall R \ge R_{\min}.$$

In `[Tir2026-22a-v2]`, the self-tube curvature cutoff was set high at $M_s = 232/25 = 9.28$, which kept $C_{\mathrm{FM}}(M_s) \approx 0.9435$ and required a large secondary subtraction weight $c_{2,\mathrm{sub}} = 1019/1000$ to satisfy Sherman-Morrison at low $k$, leaving a large cubic boundary term $b R^3$ and quadratic residual $t R^2$ that pinned the minimum near $R \approx 5.2$ at $6.0261$.

Here we make two structural upgrades while retaining the 14-scale $L=1$ and 3-scale $L=2$ Gaussian convolution virial from `v2`:

1. **Lowered Fary-Milnor / Sherman-Morrison cutoff $M_s = \frac{53}{10} = 5.3$:** lowering $M_s$ from $9.28$ to $5.3$ simultaneously boosts the Fary-Milnor self-tube constant from $C_{\mathrm{FM}}(9.28) \ge 0.943493$ to $C_{\mathrm{FM}}(5.3) \ge 1.005088$ (with max curvature-excess annihilation fraction $\le 0.1206 < 1$) and allows a jointly retuned two-term subtraction kernel:
   - $M_s = \frac{53}{10} = 5.3$, $a = \frac{67}{100} = 0.67$, $s_2 = \frac{31}{100} = 0.31$, $\alpha_{\mathrm{th}} = \frac{17}{50} = 0.34$, $c_{1,\mathrm{sub}} = \frac{187}{200} = 0.935$, $c_{2,\mathrm{sub}} = \frac{9}{1000} = 0.009$.
   - Collapsing $c_{2,\mathrm{sub}}$ from $1.019$ down to $0.009$ and raising $s_2$ from $0.0796$ to $0.31$ sharply shrinks both the boundary term $D_{\mathrm{bdry}}$ and the tail coefficient $B_\infty$, lifting the uniform minimum across all $R \ge 9/4$ from $6.026124$ to $6.128546$.
2. **Extended exact Bessel-series Sherman-Morrison certification:** because smaller $M_s$ pushes the low-$k$ Sherman-Morrison regime out to $k_0 < 4$, we upgrade `certify_sherman_morrison` from $(N_W = 16, k_0 < 3, t_{\max} = 9/4)$ to $(N_W = 24, k_0 < 4, t_{\max} = 4)$ with exact alternating/monotonic remainder bounds in outward-rounded integer arithmetic at scale $D = 10^{34}$.

## Exact Verification and Negative Controls

Run the standalone pure-Python verifier (stdlib only, zero float literals, zero `float()` calls, zero `assert` statements, AST self-audit, outward-rounded integer interval arithmetic at scale $D = 10^{34}$ and $D_{\mathrm{MOM}} = 10^{74}$):

```bash
python3 -W error verify_c22a_v3.py
```

Verified output (~15.3 s on Apple Silicon):

- **Module 0 (AST Zero-Float / Zero-Assert Self-Audit):** PASS (0 float literals, 0 `float()` calls, 0 `assert` statements).
- **Module 1 (Extended Fary-Milnor / Fenchel Self-Tube):** $g''(q) > 0$ on $(0, 4]$, straight-tube Abel check, monotone 2D lower bound on $\Psi_\perp$ over $(0, 2]$ and $(2, \pi)$, pointwise Fubini curvature-excess annihilation at $M_s = 53/10$ (max annihilation fraction $\le 0.1206 < 1$), giving $C_{\mathrm{FM}}(53/10) \ge 1.005088$.
- **Module 2 (Sherman-Morrison Zonal Transfer):** certified for all $k > 0$ ($113$ low-$k$ bins on $(0, k_0]$, $\min F \ge 0.000592$, $\min D_{\mathrm{eff}} \ge 0.047504$; $115$ high-$k$ bins on $[k_0, 8]$ with `high_gap >= 0.00086` plus exact analytic tail on $[8, \infty)$).
- **Module 3 (Virial Monotonicity, Ball Moments, Riesz Admissibility):** $P_{\mathrm{mon}}(u) > 0$ on $[0, \infty)$ ($121$ bins), $m_{00} \le 1.641069$, $n_2 \le 0.05055$, $E_{\mathrm{ball}, k^2} \le 0.06990$, Riesz admissibility $K_R'(s) < 0$ for all $s > 0$ and all $R \ge 21/10$ ($132$ bins plus exact small-$s$ and 4-IBP large-$s$ tails).
- **Module 4 (Uniform Theorem):** short-radius exclusion $C \ge 3 \implies R > 9/4$ ($1$ bin), $C = 2$ Hopf-link check $(4\pi)^4 > (766/125)^4 \cdot 8$, and exact $y = 1/R \in (0, 4/9]$ bisection ($10$ bins) certifying $\min_{R \ge 9/4} \frac{4}{3}(4\pi R^4 / g(R))^{3/4} \ge 6.128546 > 6.128$.
- **Module 5 (Planted-Error Negative Controls):** 8/8 mutations caught (`NC1_target_too_high`, `NC2_hopf_link_C2`, `NC3_short_radius_Rcut3`, `NC4_sherman_morrison_violated`, `NC5_monotonicity_Pmon_violated`, `NC6_riesz_phi_in_violated`, `NC7_fary_milnor_Ms_too_small`, `NC8_high_k_sherman_morrison_violated`).

## Files

- `verify_c22a_v3.py`: standalone zero-float Python 3 stdlib verifier.
- `c22a_v3_certificate.json`: exact rational parameters of the single-package certificate.
- `README.md`: proof summary and verification instructions.
