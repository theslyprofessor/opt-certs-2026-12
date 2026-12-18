# Union-Closed Sets Conjecture Lower Bound: $C_{6a} \ge 2807169000000 / 6944896680151 > 0.404206013319$

## Theorem

In every finite union-closed family $\mathcal{F}$ of sets containing at least one nonempty set, there exists an element contained in at least a fraction

$$
C_{6a} \ge \frac{2807169000000}{6944896680151} = 0.4042060133195480\dots > 0.404206013319
$$

of the sets in $\mathcal{F}$.

### Comparison with Prior Bounds

| Source | Exact Rational Bound | Decimal Value | Reserve $\rho$ | Margin of This Work |
| --- | --- | --- | --- | --- |
| Shao and Zhou (`aiXiv:2612.04396`, 13 Dec 2026) | $2807169 / 6944990$ | $0.4042005820022779\dots$ | $2 \times 10^{-6}$ | $+5.431317 \times 10^{-6}$ |
| `[NW2026-6aH]` (live `constants/6a.md`, 17 Dec 2026) | $18714460000 / 46299933333$ | $0.4042005820051879\dots$ | $2.00001 \times 10^{-6}$ | $+5.431314 \times 10^{-6}$ |
| **This work (`C_6a_v2`)** | **$2807169000000 / 6944896680151$** | **$0.4042060133195480\dots$** | **$103319849 / 5000000000000$** | **baseline** |

This improves the live `teorth/optimizationproblems` lower bound `[NW2026-6aH]` by $+5.431314 \times 10^{-6}$ (over $1.86 \times 10^{6}$ times the margin of `[NW2026-6aH]` over Shao and Zhou) and improves `[Tir2026-6a]` ($0.4000110528\dots$) by $+4.19496 \times 10^{-3}$.

## Mathematical Method

We retain the analytic reductions, parameters, core-strip tables, and ten-atom template tables of Shao and Zhou (`aiXiv:2612.04396`, archive SHA-256 `d63b7a6ecab39c20d0a2e7b691bac3b1b0ffc04c6edf47bb51590fe44dc2116c`):

$$
s = \frac{5958}{10000}, \quad p = 1 - s = \frac{4042}{10000}, \quad B = \frac{765}{1000}, \quad \gamma = \frac{124}{1000}, \quad K = B + \gamma + \frac{1}{2} = \frac{1389}{1000}.
$$

Section 2 of Shao and Zhou proves that if every core strip ($M, R_1, \dots, R_7$) achieves entropy-gain rate at least $\rho \in (0, K)$ and the low-entropy tail moment inequality closes with reserve $\rho$, then the maximum element frequency $p_*$ satisfies

$$
p_* \ge \frac{(1 - s) K}{K - \rho}.
$$

### Core Ceiling vs. Tail Reserve Bottleneck

Across the eight unchanged core sections ($M, R_1, \dots, R_7$; 288 strips and 1,763,800 corners), the exact minimum certified rates are:

- $M$: $17277264401186293370454153188573 / 836105769269203125000000000000000000 \approx 2.066396984234 \times 10^{-5}$
- $R_1$: $\approx 2.842087 \times 10^{-5}$
- $R_2, \dots, R_7$: all $> 4.20594 \times 10^{-5}$

Thus the core certificate already supports any reserve $\rho \le 2.066396984234 \times 10^{-5}$, more than ten times larger than the original $\rho = 2 \times 10^{-6}$ (and `[NW2026-6aH]`'s $\rho = 2.00001 \times 10^{-6}$). The only obstacle to raising $\rho$ to the core ceiling was that the dual multipliers $(A, b, c)$ in Shao and Zhou's tail moment table (`duogain124.json`, 637 bands across 9 angular sectors) were tuned tightly for $\rho = 2 \times 10^{-6}$.

### Dual Moment Re-Optimization

In each band $[\mathrm{lo}, \mathrm{hi}]$ of the tail moment check, increasing $\rho$ shifts $\eta = -\gamma(2s - 1 - 2\eta_0) + \rho$ upward and reduces $C = 2Ns - B - 1 - \eta$ by $\Delta \rho$. For fixed tilt parameters $(a, w, \xi, b_0)$, certifying a band reduces to finding dual multipliers $(A, b, c)$ with $A < 0$, $b \le 0$, $c > 0$ satisfying:

1. Positive endpoint gap:
   $$A s + b E + c z - N z^2 + \mathrm{bias} + \mathrm{offset} > 0 \quad \text{for } z \in \{\mathrm{lo}, \mathrm{hi}\}.$$
2. Pointwise entropy-envelope dominance on $(0, 1)$:
   $$W(x) + (C - b) H(x) - \omega \min(x, 1-x) - A x \ge \mathrm{rot}(x)\, c\, x \quad \forall x \in (0, 1).$$

Both conditions are linear in $(A, b, c)$. Using a cutting-plane LP with exact rational rounding and adaptive bisection of wide $[\mathrm{lo}, \mathrm{hi}]$ bands where needed (adding 38 sub-bands total, from 637 to 675 bands across the same 9 sectors), we construct `duogain124_v2.json` certifying

$$
\rho = \frac{206639698}{10^{13}} = \frac{103319849}{5000000000000} = 0.0000206639698 < \min_{j \in \{M, R_1, \dots, R_7\}} \mathrm{rate}_j,
$$

within $4.24 \times 10^{-14}$ of the exact core-strip ceiling. Substituting $\rho = 103319849 / 5000000000000$ into $p_* \ge (1 - s)K / (K - \rho)$ yields

$$
p_* \ge \frac{(4042/10000)(1389/1000)}{1389/1000 - 103319849/5000000000000} = \frac{2807169000000}{6944896680151} = 0.4042060133195480\dots
$$

## Files and Verification

- `duogain124_v2.json` (78 KB, SHA-256 `ee9c9926fafb3c51c043e92b99ed81209b659e4f6dff6fc285c48973565ec5ce`): re-optimized 9-sector, 675-band rational dual moment certificate at $\rho = 0.0000206639698$.
- `verify_c6a_v2.py`: standalone pure-Python standard-library verifier with zero float literals, zero `float()` calls, and zero `assert` statements. Replaces floating-point root proposals in the upstream spline and angle helpers with exact integer binary search (`isqrt`), verifies all elementary, Gibbs, extra-corner, parameter, and 391,786 tail-interval inequalities across all 9 sectors, checks $\rho \le \min \mathrm{rate}_j$ against all 8 exact core rates, checks the final rational deduction, and runs 7 planted-error negative controls.

### How to Run

```bash
python3 -W error verify_c6a_v2.py
```

Expected runtime: ~7.6 seconds on Apple Silicon (`9` sectors in parallel via `concurrent.futures.ProcessPoolExecutor`), exiting with code `0` and rejecting `7/7` planted-error negative controls.

### Full Upstream End-to-End Replay

Replacing `data/duogain124.json` with `duogain124_v2.json` and setting `RHO = Q('0.0000206639698')` in Shao and Zhou's full `verify.py` passes all joint-cost boxes (`3419 + 1108 + 3743`), Gibbs cells (`444`), report bounds (`119` bands, `621` boxes, `12729` intervals), moment bounds (`9` sectors, `675` bands, `391786` intervals), all 8 core sections (`288` strips, `1763800` corners), and all 46 ten-atom template groups (`46841663` template pairs).
