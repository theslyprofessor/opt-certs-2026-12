# Certified Uniform Lower Bound $C_{22a} \ge \frac{3013}{500} = 6.026$

## Theorem

Under the unit tube-radius convention for ropelength $\operatorname{Rop}(K)$ (as in entry `22a` of Terence Tao's `teorth/optimizationproblems`), every nontrivial knot or finite link $K$ with minimal crossing number $C(K)$ satisfies

$$\operatorname{Rop}(K) \ge \frac{3013}{500}\,C(K)^{3/4} = 6.026\,C(K)^{3/4}.$$

This improves the live uniform lower bound $C_{22a} \ge \frac{1501}{250} = 6.004$ of Varlamov and Klotz (`[VK2026]`) by $+\frac{11}{500} = +0.022$ (with no open PRs on `22a` in `teorth/optimizationproblems`), using no external small-crossing ropelength bounds beyond classical Fary-Milnor / Fenchel ($L \ge 4\pi$).

## Mathematical Mechanism of Improvement

In the Fourier flat-tube / Sherman-Morrison / multi-scale Gaussian convolution virial framework of `[VK2026]`, any single-package certificate valid for all $R = (3L/4)^{1/3} \ge R_{\min} = 21/10$ yields a uniform crossing-number upper bound

$$4\pi\,C(K) \le g(R) := M R^4 + b R^3 + t R^2 - d + e \exp(-4 s_2 R^2),$$

and hence a uniform ropelength-to-crossing ratio

$$\frac{L}{C(K)^{3/4}} \ge \frac{4}{3}\left(\frac{4\pi}{g(R)/R^4}\right)^{3/4} \qquad \forall R \ge R_{\min}.$$

In `[VK2026]`, Theorem 1.1 used a 7-scale $L=1$ / 2-scale $L=2$ virial package (`Package S'`, with $M_s = 8$, $a = 7/10$, $s_2 = 1/5$, $c_{1,\mathrm{sub}} = 939/1000$, $c_{2,\mathrm{sub}} = 1895/1000$), giving $M \le 1.653980$, $b \le 0.107792$, $t \le 0.890903$, and minimum ratio $6.00415$ near $R \approx 4.9$.

We jointly optimize the two-term subtraction kernel $(M_s, a, s_2, \alpha_{\mathrm{th}}, c_{1,\mathrm{sub}}, c_{2,\mathrm{sub}})$ together with a 14-scale $L=1$ and 3-scale $L=2$ Gaussian convolution virial (all exact rationals in `c22a_v2_certificate.json`), keeping the $k^2$-weighted virial term inside the Riesz admissibility check (`in_riesz_k2 = True`):

- **Subtraction kernel parameters:** $M_s = \frac{232}{25} = 9.28$, $a = \frac{124}{125} = 0.992$, $s_2 = \frac{199}{2500} = 0.0796$, $\alpha_{\mathrm{th}} = \frac{703}{1000}$, $c_{1,\mathrm{sub}} = \frac{941}{1000}$, $c_{2,\mathrm{sub}} = \frac{1019}{1000}$.
- **Multi-scale $L=1$ virial ($M_1 = 14$, $\max a_1 = 16$):** reduces the leading ball-energy coefficient from $1.653980$ down to $m_{00} \le 1.641069$ while keeping the Hessian norm $n_2 \le 0.05055$ and $k^2$ excess $E_{\mathrm{ball}, k^2} \le 0.06990$.
- **Multi-scale $L=2$ virial ($M_2 = 3$):** scales $[1/30, 1/12, 1/5]$ with positive weights $[340, 233, 1534] \times 10^{-6}$.
- **Local 4-IBP Lipschitz acceleration for Riesz certification:** for $s \ge 3$, differentiating $G(s) = (2\pi^2 s)^{-1}\int_0^\infty f(k)\sin(ks)\,dk$ twice and integrating by parts four times gives the exact local bound
  $$|G''(s)| \le \frac{1}{2\pi^2}\left(\frac{\|(k^2 f)^{(4)}\|_1}{s^5} + \frac{2\|(k f)^{(4)}\|_1}{s^6} + \frac{2\|f^{(4)}\|_1}{s^7}\right),$$
  reducing Riesz bisection on $[1/50, 18]$ from $>1700$ bins to $170$ bins while remaining 100% rigorous in outward-rounded integer arithmetic.

## Exact Verification and Negative Controls

Run the standalone pure-Python verifier (stdlib only, zero float literals, zero `float()` calls, zero `assert` statements, outward-rounded integer interval arithmetic at scale $D = 10^{34}$ and $D_{\mathrm{MOM}} = 10^{74}$):

```bash
python3 -W error verify_c22a_v2.py
```

Verified output (~16.4 s on Apple Silicon):

- **Module 1 (Extended Fary-Milnor / Fenchel Self-Tube):** $g''(q) > 0$ on $(0, 4]$, straight-tube Abel check, monotone 2D lower bound on $\Psi_\perp$ over $(0, 2]$ and $(2, \pi)$, pointwise Fubini curvature-excess annihilation at $M_s = 232/25$ (max annihilation fraction $\le 0.2111 < 1$), giving $C_{\mathrm{FM}}(232/25) \ge 0.943493$.
- **Module 2 (Sherman-Morrison Zonal Transfer):** certified for all $k > 0$ ($10$ low-$k$ bins on $(0, k_0]$, $\min F \ge 0.104666$, $\min D_{\mathrm{eff}} \ge 0.434068$; $423$ high-$k$ bins on $[k_0, 8]$ plus exact analytic tail on $[8, \infty)$).
- **Module 3 (Virial Monotonicity, Ball Moments, Riesz Admissibility):** $P_{\mathrm{mon}}(u) > 0$ on $[0, \infty)$ ($121$ bins), $m_{00} \le 1.641069$, $n_2 \le 0.05055$, $E_{\mathrm{ball}, k^2} \le 0.06990$, Riesz admissibility $K_R'(s) < 0$ for all $s > 0$ and all $R \ge 21/10$ ($170$ bins plus exact small-$s$ and 4-IBP large-$s$ tails).
- **Module 4 (Uniform Theorem):** short-radius exclusion $C \ge 3 \implies R > 9/4$, $C = 2$ Hopf-link check $(4\pi)^4 > (3013/500)^4 \cdot 8$, and exact $y = 1/R \in (0, 4/9]$ bisection ($16$ bins) certifying $\min_{R \ge 9/4} \frac{4}{3}(4\pi R^4 / g(R))^{3/4} \ge 6.026124 > 6.026$.
- **Module 5 (Planted-Error Negative Controls):** 6/6 mutations caught (`NC1_target_too_high`, `NC2_hopf_link_C2`, `NC3_short_radius_Rcut3`, `NC4_sherman_morrison_violated`, `NC5_monotonicity_Pmon_violated`, `NC6_riesz_phi_in_violated`).

## Files

- `verify_c22a_v2.py`: standalone zero-float Python 3 stdlib verifier.
- `c22a_v2_certificate.json`: exact rational parameters of the single-package certificate.
- `README.md`: proof summary and verification instructions.
