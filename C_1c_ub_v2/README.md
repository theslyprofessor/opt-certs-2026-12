# Upper Bound Certificate for $C_{1c}$ (Barnard-Steinerberger Autocorrelation Constant)

## Result

$$C_{1c} \le \frac{41075347}{100000000} = 0.41075347$$

This strictly improves the live world record `[Iqb2026v]` (`821507 / 2000000 = 0.4107535*`) by `3 / 100000000 = 3.0e-8` (and `[Tir2026-1c]` `0.410755` by `1.53e-6`).

## Method & Key Refinements

Building on the doubled-circle periodic reduction $\mathbb{T}_{2L_0}$ ($\omega = 44934094579 / 10^{10}$, $L_0 = 2\pi / \omega \in (1.398311, 1.398312)$) of `[See2026-1c]`, `[Tir2026-1c]`, and `[Iqb2026v]`, this certificate combines five exact rational tightenings:

1. **Degree-26 nonnegative cosine kernel:** $P(z) = \sum_{j=0}^{26} p_j \cos(j\omega z)$ with strictly positive exact rational Fourier coefficients $p_j > 0$, $\sum p_j = 1$, curvature $\frac{1}{2}\sum p_j (j\omega)^2 \le B = 413/10$, lowering the uniform cap to $u = 0.402989843559\ldots$ ($U_{\text{exact}} = 0.405011468439\ldots < 4055/10000$), with global nonnegativity $P(t) \ge 0$ on $[-1, 1]$ certified in 9 integer Bernstein leaves.
2. **2-step extended doubled window:** Certifies $P(z) \ge 44/100$ on $|z| \le 7/50$ (1 Bernstein leaf) and $P(z) \ge 95/1000$ on $|z| \le 9/40$ (1 Bernstein leaf), verifying both cascade steps across all doubled bands.
3. **20-segment exact Pythagorean-tangent trigonometric duals (degree 32):** Replaces Young's inequality with the exact lower bound $F_{\text{trig}}(t) = \mathbf{1}_{t > t_{\text{cut}}} \max(0, 1 - \cos(\omega r) t - \sin(\omega r)\sqrt{1 - t^2})$, lower-bounded via 20 exact integer Pythagorean triples $(a_k, b_k, c_k)$ ($a_k^2 + b_k^2 = c_k^2$, $\sqrt{1 - t^2} \le (c_k - a_k t)/b_k$) and certified across 467 exact integer Bernstein leaves.
4. **Exact bathtub cosine-window curvature bound:** On $|w| \le R_{\text{test}}$, $\phi(w) \ge \phi_{\text{lo}}(\omega, R_{\text{test}}) \min(1, w^2/R_{\text{test}}^2)$, yielding $c_{\text{curv}} = \phi_{\text{lo}}(\omega, R_{\text{test}}) / R_{\text{test}}^2$ ($R_{\text{test}} = 44/1000$ on Case 1, $52/1000$ on Cases 2-4).
5. **8-subcase coupled $\Phi_{\text{opp}} + \Phi_{\text{ann}} \le \delta$ pure-rational Legendre-dual split & 4-radius monotone ladder:** Partitions $\tau = \Phi_{\text{opp}}/\delta \in [0, 1]$ into 8 subcases $[k/8, (k+1)/8]$ with exact rational Legendre duals $\lambda \in \{7/10, 85/100, 1, 12/10, 15/10\}$ across a 4-radius monotone ladder $r_4 = 150/10000 < r_3 = 175/10000 < r_2 = 200/10000 < r_1 = 228/10000$ covering all `3,998` contiguous bands.

## Independent Zero-Float Verification

Run the standalone pure-Python 3 stdlib verifier:

```bash
python3 -W error -B -O -I verify_c1c_ub_v2.py
```

- Pure Python 3 standard library only (`fractions.Fraction`, `int`, `math.{comb,factorial,isqrt,lcm}`).
- Self-checked AST hygiene: `0` float literals, `0` `float()` calls, `0` `assert` statements.
- Verifies all `3,998` contiguous bands (`global min margin = +2.874325e-6`), `11` kernel Bernstein leaves, and `467` dual Bernstein leaves in **~8.19 s** (11 s including all 8 negative controls).
- Rejects **8/8** planted-error negative controls (`NC1_too_low_m`, `NC2_bad_kernel_p`, `NC3_bad_dual_intercept`, `NC4_nonmonotone_radii`, `NC5_bad_z_cut_separation`, `NC6_bad_a_split_gap`, `NC7_invalid_pyth_triple`, `NC8_negative_dual_slope`).
