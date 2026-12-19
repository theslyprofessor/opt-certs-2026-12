# Constant 104a: New Lower Bound for the Balance Constant of Finite Posets (1/3-2/3 Conjecture)

## Result

For every finite poset $P$ that is not a chain, the balance constant $\delta(P)$ satisfies

$$\delta(P) > \frac{3839}{12500} = 0.30712,$$

strictly improving the live world record $\frac{6141}{20000} = 0.30705$ ([Gu2026]) by $+\frac{7}{100000} = +0.00007$.

## Proof Mechanism & Improvements over [Gu2026]

The proof rests on the exact same 7 literature inputs (`OneThird.Inputs` in [Gu2026]: Kahn-Saks [KS84] plus 6 linear-extension inequalities of Bai-Chan [BC26]) and derives a contradiction from the standing hypothesis $\delta(P) \le q = 3839/12500$ via two quantitative tightenings:

1. **Tighter Global Displacement Bound ($M < 0.738$ vs $0.782$ in [Gu2026], Section 4):**
   - In Lemma 4.5 (global $B_*$), $d_1 = t_1 \le 1$ together with $L_4(\ell) = 4 - q\ell(1 + 1/\ell)^4$ (increasing on $[1, 3]$ with $L_4(2.29) > 1$) and $a_\ell + 3 b_\ell > 1$ forces $\ell < 2.29$, replacing [Gu2026]'s linear-envelope bound $\ell < 2.88$.
   - Applying the opposite $\Gamma_0$ split $\Gamma_0 \le 1 - p + \lambda_0 p \ell$ ($F_0 \le 1 - \tau/\ell$ when $p\ell > \tau$) across the entire range $\ell \in [1, 2.29]$ (and pairing it with $\nu \in \{0, 1\}$ and eq. (4.10) on 55 subintervals of $[1, 2.10]$ plus $[2.10, 2.29]$) yields $B_*(x) \le 0.409 + 0.60 x$ (vs $0.450 + 0.630 x$ in [Gu2026]).
   - Propagating this into the global displacement cases ($j \le 2$, $j = 3$ merged Cauchy-Schwarz, and $j \ge 4$) drops the global height displacement bound from $|h_i - i| < 0.782$ to $|h_i - i| < 0.738 = 369/500$.

2. **$h$-Partitioned Coupling of $|T| = 2$ (Proposition 6.3) with Local Proposition 4.2:**
   - Instead of combining the global worst-case $h_4$ lower bound (attained near $h \approx 0.231$) with the global worst-case $g$, $F$, $B_g$, $\mathbb{E}[B]$, and $\Pr(B > 1)$ bounds (attained at the endpoints of $h \in [0.208, 0.282]$), we partition $h \in [0.208, 0.282]$ into 4 contiguous subintervals:
     - $[0.208, 0.224]$, $[0.224, 0.232]$, $[0.232, 0.242]$ $\mapsto$ **Regime A** ($\Delta_m \ge 0.536 + 3\xi$, $g < 0.2827$, $B_0 = 0.0111$, $x \ge 0.152$, $\mathbb{E}[B] \ge 0.218$, $\Pr(B>1) \ge 0.050$)
     - $[0.242, 0.282]$ $\mapsto$ **Regime B** ($\Delta_m \ge 0.585 + 3\xi$, $g < 0.2835$, $B_0 = 0.0155$, $x \ge 0.160$, $\mathbb{E}[B] \ge 0.206$, $\Pr(B>1) \ge 0.038$)
   - In Local Proposition 4.2, splitting $[2.10, 2.47]$ at $2.29$ using $L_4(2.29) > 1$ and using $M < 0.738$ closes both Regime A and Regime B with strict rational margins.
   - Sections 5 (only two minimal elements), 6.2 ($l \neq 5$), and 7 ($l \ge 6$) all close with wide margins against $M < 0.738$.

## Verification

Run the self-contained zero-float exact rational verifier:

```bash
python3 /Users/ntiruviluamala/math-wave/C_104a_v1/verify_104a.py
```

### Verification Summary

- **Exact bound verified:** `3839/12500 = 0.30712` (vs `6141/20000 = 0.30705`)
- **Arithmetic:** 100% `fractions.Fraction` and `int`; AST self-audit confirms zero `float` literals and zero `math`/`decimal`/`numpy` imports.
- **Transcendental bounds:** Exact rational Taylor series with proven remainder bounds for $e$ and $\log(x)$ ($x > 1$); exact rational Möbius transforms $(1+z)^n P((l+rz)/(1+z))$ for polynomial positivity on closed intervals; exact rational quadratic discriminants.
- **Negative controls:** 7/7 planted-error negative controls fail as expected (`NC1` through `NC7` covering Sections 3, 4-Global, 4-Local, 5, 6-T2 polynomial, 6-T2 $g_0$ cap, and 6-l5).
- **Runtime:** ~0.08s.
