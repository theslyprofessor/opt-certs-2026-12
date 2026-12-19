# Constant 8a: Classical Zero-Free Region Constant for the Riemann Zeta Function

## Verified Upper Bound

$$C_{8a} \le 4.81398$$

That is, $\zeta(\sigma + it) \ne 0$ for all $|t| \ge 2$ and $\sigma \ge 1 - \frac{1}{4.81398 \log|t|}$.

This strictly improves the prior best classical explicit bound $4.81406$ of Varlamov [V2026] by $0.00008$, crossing the $4.814$ threshold while using the exact same eight published inputs and analytic reduction.

## Method and Improvements over [V2026]

1. **2D $(L, A)$ Band Partitioning (exact tightening of $\sigma_{\max}$):**
   In [V2026], the search domain $(L, A) \in [28.7296, L_{\mathrm{hi}}] \times [1/6, 1/R]$ was partitioned only in $L$, imposing the global loose upper bound $\sigma(L, A) \le 1 - (1/6)/\mathrm{logCutoff}(L_{\mathrm{hi}})$ even near $A = 1/R \approx 0.2077$. Because $\sigma(L, A) = 1 - A / \mathrm{logCutoff}(L) \le 1 - A_{\mathrm{lo}} / \mathrm{logCutoff}(L_{\mathrm{hi}})$ on every sub-rectangle $[L_{\mathrm{lo}}, L_{\mathrm{hi}}] \times [A_{\mathrm{lo}}, A_{\mathrm{hi}}]$ (the same monotone bound already formalized in `Bands.lean`), splitting the top $L$-region $[82.0, 82.327]$ at $A = 200/963 = 1/4.815$ tightens $\sigma_{\max}$ on the critical strip $[82.25, 82.327] \times [200/963, 50000/240699]$ and yields $+2.7 \times 10^{-5}$ in margin across 9 bands whose union is certified to cover $[28.7296, 82.327] \times [1/6, 50000/240699]$ with zero gaps.
2. **Degree-8 Polynomial Autocorrelation Kernel:**
   Upgrades $q(y) = (1-y^2)(1 + c_1 y^2)$ (degree 4) on the critical top bands to $q(y) = (1-y^2)(1 - 0.1224289 y^2 + 0.0060341 y^4 - 0.0006337 y^6)$ with half-width $a = 0.52686830$, verified strictly decreasing on $(0, 1]$ via exact rational Bernstein coefficients of $q'$.
3. **Extended Prime Contribution with Adaptive Interval Bisection:**
   Includes primes $p \le 199$ on the critical top band with priority-queue adaptive bisection on $[0, \pi]$ (baby-step giant-step complex evaluation avoiding exponential interval growth) and exact closed-form rational moments $\int_0^d u^n (a_1 - e^u) w(u)\,du$.

## Published Inputs (Identical to [V2026])

- Kadiri [K2005], Theorem 1.1 ($R_0 = 5.69693 < 6$), Proposition 2.1, and (28)
- Platt and Trudgian [PT2021], Theorem 1 (RH up to $H = 3 \cdot 10^{12}$)
- Yang [Y2024], Corollary 1.2 (zero-free region with constant $21.233$ for $t \ge 3$)
- Lehman [L1966], Lemmas 1 and 2
- Nemes [N2017], (4.1)-(4.2) and (1.8) with $N = 4$ (Stirling expansion for $\psi$)

## Verification

The standalone verifier `certify_c8a.py` uses **100% zero-float pure Python `int` and `fractions.Fraction`** (128-bit outward-rounded scaled-integer interval arithmetic, exact `Fraction` polynomial Sturm sequences, zero external dependencies).

```bash
python3 /Users/ntiruviluamala/.claude/skills/math-proof-audit/scripts/ast-zero-float-check.py \
  /Users/ntiruviluamala/math-wave/C_8a_v1/certify_c8a.py
/usr/bin/time -l python3 -W error /Users/ntiruviluamala/math-wave/C_8a_v1/certify_c8a.py
```

### Summary of Certification Run

- **Claim:** `C_8a <= 4.81398`
- **AST Zero-Float Audit:** PASS (0 violations)
- **Planted-Error Negative Controls:** 7/7 rejected (`NC1`: impossible $R=4.80000$; `NC2`: negative $a_k$; `NC3`: non-monotone $q$; `NC4`: non-decreasing multiplier $p$; `NC5`: Sturm paired-positivity violation; `NC6`: 2D band coverage gap; `NC7`: Yang crossover violation)
- **Global Certified Minimum Margin:** `> 1.3904e-6` (`endpoint_lo = 3.2293e-6` on Band 6c, independently cross-checked against FLINT/Arb 160-bit balls: `3.2244e-6`)
- **Partition Size:** 9 bands, 1,029 closed $(L, A)$ leaves, 17,020 prime intervals
- **Runtime / Memory:** ~17.7 s wall time, ~22 MB peak RSS (`python3 -W error`)
