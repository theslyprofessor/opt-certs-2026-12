# Upper Bound Certificate for $C_{1c}$ (Barnard-Steinerberger Autocorrelation Constant)

## Result

$$C_{1c} \le \frac{82151}{200000} = 0.410755$$

This strictly improves the previous live upper bound $821517 / 2000000 = 0.4107585$ ([See2026-1c]) by $7 / 2000000 = 3.5 \times 10^{-6}$.

## Method and Key Improvements over [See2026-1c]

Building on the doubled-circle periodic reduction $\mathbb{T}_{2L_0}$ ($L_0 = 2\pi / \omega \in (1.398311, 1.398312)$, $2 L_0 > 2.7966 > 2$, $\omega = 44934094579 / 10^{10}$) of [See2026-1c], we introduce six exact refinements:

1. **Two-radius monotone split ($r_2 < r_1$):** Since $0 < r_2 = 16/1000 < r_1 = 43/2000$, pointwise $\tau_{r_2}(z) \le \tau_{r_1}(z)$ implies $a_{r_2} \le a_{r_1}$ for every $f \ge 0$.
   - **Case 1 ($a_{r_1} \ge 391/1000$):** Uses $r_1 = 43/2000 = 0.0215$ across $1{,}600$ fine bands of width $10^{-5}$ in the doubled regime, cutting $\delta / b$ significantly where the margin is tightest.
   - **Case 2 ($a_{r_1} < 391/1000$, hence $a_{r_2} < 391/1000$):** Switches to $r_2 = 16/1000 = 0.016$ across $2{,}281$ bands ($g \in [119/10000, 2400/10000)$) covering the doubled ($a_* \ge 0.356$), middle ($0.335 \le a_* < 0.356$), and ordinary ($a_* < 0.335$) regimes.
2. **Degree-14 Fejer-Riesz kernel:** $P(z) = \left|\frac{1}{S}\sum_{k=0}^{14} w_k e^{ik\omega z}\right|^2 = \sum_{j=0}^{14} p_j \cos(j\omega z)$ with 15 integer weights (`kernel_w` in `certificate.json`), strictly positive Fourier coefficients $p_j > 0$, $\sum p_j = 1$, curvature $\frac{1}{2}\sum p_j (j\omega)^2 \le B = 41$, lowering the uniform cap from $u \approx 0.403218$ to $u \approx 0.402997$.
3. **Extended doubled-regime window ($s = 1/5 = 0.20$):** Certifies $P(z) \ge 17/100$ on $|z|_{L_0} \le 1/5$ via exact Bernstein check (1 leaf), and verifies $A(z) \le D_{0.05} \le a_* P_{\min} \le \theta P(z)$ on $0.05 < |z|_{L_0} \le 0.20$ on every doubled band, reducing the inner-$H$ penalty $\delta / \phi(s - R_{\max})$.
4. **Per-row Young inequality parameter $\eta_k \in (0, 1)$:** Replaces fixed $\eta = 1/4$ in $|u_1 - u_2|^2 \ge (1-\eta)|u_1|^2 - (1/\eta - 1)|u_2|^2$ with degree-22 Chebyshev lower envelopes tuned per regime ($\eta \in \{1/10, 1/8, 1/6, 1/5, 1/4, 1/3\}$), certified via exact integer Bernstein de Casteljau bisection (73 leaves in Case 1, 82 leaves in Case 2).
5. **Tighter opposite-lift rectangle cover and Lemma 4 variance bound:** Partitions $U_0 = [z_0, L_0 - z_0]$ into $S_1, S_2$ without pre-enlarging $U_0$, enlarging only the second factor by $r$ ($\widetilde{S}_k = S_k \pm r$), reducing rectangle diameter by $2r$ and tightening $\phi_{\min}$ in both `lift_cap` and Lemma 4, while retaining the exact $Q / (2m)$ factor in the Lemma 4 error term.
6. **Tighter completion of square:** Retains the $-p_1 c D$ term in $(u + p_1 c)^2 + (1 - u - p_1 c) D$, replacing $(u p_1)^2$ by $((u - D/2) p_1)^2$.

## Verification

Run the zero-dependency, zero-float, zero-assert exact rational verifier:

```bash
python3 -B -O -I verify_c1c_ub.py
```

### Summary of Verified Output

- **Bound:** $C_{1c} \le 82151/200000 = 0.410755$ (gain $7/2000000 = 3.5 \times 10^{-6}$ below $821517/2000000$)
- **Runtime:** ~1.87 s (pure Python 3 stdlib `fractions.Fraction` / `int` only)
- **AST audit:** 0 `float` literals, 0 `float` references, 0 `assert` statements
- **Minimum contradiction margins (all 3,881 bands strictly positive):**
  - `case1_double` (1,600 bands): $\ge +2.9860 \times 10^{-5}$
  - `case2_double` (350 bands): $\ge +4.7689 \times 10^{-4}$
  - `case2_middle` (210 bands): $\ge +1.1475 \times 10^{-4}$
  - `case2_ordinary` (1,721 bands): $\ge +2.0842 \times 10^{-3}$
- **Planted-error negative controls:** 8/8 rejected (`NC1_too_low_m`, `NC2_bad_kernel_w`, `NC3_bad_dual_intercept`, `NC4_nonmonotone_radii`, `NC5_bad_z_cut_separation`, `NC6_bad_a_split_gap`, `NC7_bad_t_cut`, `NC8_negative_dual_slope`)

## Files and SHA-256 Digests

- `certificate.json`: `a47dca1d063ffa4a4b228249d6963c67be8dfbf544a6852a8d29b4d5a2116968`
- `verify_c1c_ub.py`: `c19c13ed07101ed32e0a20ad3c9083826ee13791b886e3dbd88ca6feeb47a00c`
