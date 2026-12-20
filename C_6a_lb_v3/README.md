# Union-Closed Sets Conjecture Lower Bound: $C_{6a} \ge 65283 / 161507 > 0.404211582160$

## Theorem

In every finite union-closed family $\mathcal{F}$ of sets containing at least one nonempty set, there exists an element contained in at least a fraction

$$
C_{6a} \ge \frac{65283}{161507} = \frac{2807169}{6944801} = 0.40421158216052555\dots > 0.404211582160
$$

of the sets in $\mathcal{F}$.

### Comparison with Prior Bounds

| Source | Exact Rational Bound | Decimal Value | Reserve $\rho$ | Margin of This Work |
| --- | --- | --- | --- | --- |
| Shao and Zhou (`aiXiv:2612.04396`, 13 Dec 2026) | $2807169 / 6944990$ | $0.4042005820022779\dots$ | $2 \times 10^{-6}$ | $+1.1000158 \times 10^{-5}$ |
| `[NW2026-6aH]` (17 Dec 2026) | $18714460000 / 46299933333$ | $0.4042005820051879\dots$ | $2.00001 \times 10^{-6}$ | $+1.1000155 \times 10^{-5}$ |
| `[Tir2026-6a-v2]` (live `constants/6a.md`, 18 Dec 2026) | $2807169000000 / 6944896680151$ | $0.4042060133195480\dots$ | $103319849 / 5000000000000$ | $+5.5688410 \times 10^{-6}$ |
| **This work (`C_6a_lb_v2`)** | **$65283 / 161507$** | **$0.4042115821605255\dots$** | **$199 / 5000000$** | **baseline** |

This improves the live `teorth/optimizationproblems` lower bound `[Tir2026-6a-v2]` by $+5.568841 \times 10^{-6}$ (breaking through the $M$-section core ceiling of $2.0664 \times 10^{-5}$ to unlock $\rho = 3.98 \times 10^{-5}$, a $1.926\times$ increase in certified reserve).

## Mathematical Method

We retain the analytic reductions, parameters, ten-atom template tables, and 275 untouched core strips of Shao and Zhou (`aiXiv:2612.04396`, archive SHA-256 `d63b7a6ecab39c20d0a2e7b691bac3b1b0ffc04c6edf47bb51590fe44dc2116c`):

$$
s = \frac{5958}{10000}, \quad p = 1 - s = \frac{4042}{10000}, \quad B = \frac{765}{1000}, \quad \gamma = \frac{124}{1000}, \quad K = B + \gamma + \frac{1}{2} = \frac{1389}{1000}.
$$

In `[Tir2026-6a-v2]`, raising $\rho$ stopped at the `M-b05 [0.5750, 0.5775]` strip ceiling of $2.066397 \times 10^{-5}$. Three structural observations break through this bottleneck without invalidating any of the 46,841,663 upstream ten-atom template pair checks:

1. **Opposite-slope interval splitting**: On marked strips with weight $w = 1 - \gamma/\mathrm{marked} \approx 0.09$, the marked score $z(H)$ increases with $H$ while the unmarked floor from `plain-s07` decreases with $H$. Taking $\min z + \min \mathrm{plain}$ over a wide strip $[0.5750, 0.5775]$ throws away interval-width slack. Splitting `plain-s07` $[0.5750, 0.5900]$ into 14 sub-strips (retaining the exact same offset vector $D$) and splitting `M-b05` and `R1-b05` recovers this slack.
2. **Convex-hull $D$-preservation across merged template Group 17**: In `verify_profile.cpp`, the 8 sheets `M-b05`, `R1-b05`, ..., `R7-b05` share an identical header ($n=57, N=1596$, Group 17) and are merged via $\max_m (D_m[i] + D_m[j])$ over all 10 existing offset vectors $D_0, \dots, D_9$. Any integer-floored convex combination $D_{\mathrm{new}}[l] = \lfloor \sum_{m=0}^9 u_m D_m[l] \rfloor$ with $u_m \ge 0$, $\sum_m u_m = 1$ satisfies $D_{\mathrm{new}}[i] + D_{\mathrm{new}}[j] \le \max_m (D_m[i] + D_m[j])$ for all $i, j$, preserving every Group 17 ten-atom template pair check identically.
3. **Middle/high handoff threshold optimization**: Shifting the partition threshold between the middle-entropy cover $M$ ($[0.12, \mathrm{mid}]$) and the high-entropy cover $R_1, \dots, R_7$ ($[\mathrm{mid}, 0.70]$) from $\mathrm{mid} = 0.58$ to $\mathrm{mid} = 5783/10000 = 0.5783$ balances `M-b05` ($\ge 4.0485 \times 10^{-5}$) and `R1-b05` ($\ge 4.0236 \times 10^{-5}$), while prepending $[0.5783, 0.5800]$ to `R2..R7-b05` achieves rates $\ge 1.304 \times 10^{-3}$. All 275 untouched core strips already have rate $\ge 3.984056 \times 10^{-5}$ (`R1-p01`).
4. **Tail moment dual re-optimization**: Using a scaled cutting-plane LP with $(a, w)$ re-optimization and adaptive band bisection across all 9 sectors, we certify the tail moment dual at $\rho = 199 / 5000000 = 0.0000398$ (734 bands, 510,319 intervals).

Substituting $\rho = 199 / 5000000$ into $p_* \ge (1 - s)K / (K - \rho)$ gives:

$$
p_* \ge \frac{(4042/10000)(1389/1000)}{1389/1000 - 199/5000000} = \frac{2807169}{6944801} = \frac{65283}{161507} = 0.40421158216052555\dots
$$

## Files and Verification

- `verify_c6a_v2.py` (SHA-256 `9cd20372e57586c934cb8be52cf8d4676dd651c6c01d9b7c9862d10b2c7085e5`): standalone pure-Python 3 stdlib verifier. AST audit: `0` float literals, `0` `float()` calls, `0` true divisions (`ast.Div`), `0` `assert` statements (`ast.Assert`). Verifies all elementary/Gibbs/extra-corner checks, all 9 sectors / 734 bands / 510,319 tail intervals, all 14 patched `plain-s07` strips (83,160 corners), all 19 patched Group 17 strips (121,296 corners + convex-hull $D$ weights), all 8 untouched core minimums, the final rational deduction, and `10/10` planted-error negative controls.
- `cert_c6a_v2.json` (489,905 bytes, SHA-256 `abbdca03b697b85b77dbb91b026ebc7797414953ede3477c765b74b99a245256`): combined standalone certificate containing the 9-sector tail moment dual and the exact-integer core patch (`plain-s07` + Group 17 headers/pool/strips).

### How to Run

```bash
python3 -W error verify_c6a_v2.py
```

Expected runtime: ~10.5 seconds on Apple Silicon, exiting with code `0` and rejecting `10/10` planted-error negative controls.

### Upstream C++ Cross-Check

Both patched template groups were independently verified with Shao and Zhou's compiled C++ verifier (`verify_profile.cpp` with `-std=c++17 -O3 -fsanitize=undefined -fno-sanitize-recover=all`):
- Group 37 (`plain-s07`, 14 strips): `1,103,355` pairs, `8,266,725` segments, max depth `28`, PASS.
- Group 17 (`M-b05`, `R1..R7-b05`, original + all 19 new strips): `1,274,406` pairs, `12,008,821` segments, max depth `28`, PASS.
