# C_17a v2 Upper Bound Record: Diagonal Ramsey Growth Constant < 3.420378687

## Result

We prove the strict asymptotic upper bound on the diagonal Ramsey growth constant $C_{17} = \limsup_{k \to \infty} R(k, k)^{1/k}$:

$$C_{17} \le \exp\!\left(\frac{614875635953789}{5 \cdot 10^{14}}\right) = \exp\!\left(\frac{1229751271907578}{10^{15}}\right) = 3.420378686212919\ldots < \frac{3420378687}{10^9} = 3.420378687.$$

Comparison against live `constants/17a.md` and open PR #1094:

| Bound | Exact Exponent | Reference | Gain vs Previous |
| ----- | -------------- | --------- | ---------------- |
| $3.4270852$ | $615855045157931 / (5 \cdot 10^{14})$ | [Gu2026] (live) | baseline (CFW score) |
| $3.424434455$ | $1230936335241469 / 10^{15}$ | [NW2026-17a] (live) | $-0.00265070$ |
| $3.421156003$ | $1229978506386289 / 10^{15}$ | PR #1094 (`C_17a`) | $-0.00327845$ |
| **$3.420378687$** | **$614875635953789 / (5 \cdot 10^{14})$** | **This record (`C_17a_v2`)** | **$-0.00077732$ vs PR #1094 ($-0.00405577$ vs live)** |

## Mathematical Mechanism (Zero New Analytic Lemmas)

This record relies exclusively on the proved analytic lemmas of Gu (2026, Zenodo 25218092, based on the Chen-Fan-Wang two-set score): `lem:ub-start`, `lem:ub-step`, `lem:ub-density`, `lem:ub-log`, Proposition `prop:offdiag`, and the `From O to I` and `From I to O` arguments. Four structural improvements over PR #1094 drive the gain:

1. **Multi-O Pareto Frontier per Row**:
   In `lem:ub-start`, each density row $p_i = 1 - i/N$ only requires *any* proved unrestricted off-diagonal bound $\log R(k, \ell) \le a_O k + b_O \ell + o(k+\ell)$. Varying the starting parameter $s \in \{0.184, 0.186, 0.188, 0.190, 0.192, 0.195, 0.198\}$ in `From I to O` produces a 7-line convex Pareto frontier of unrestricted bounds $O^{(0)}, \dots, O^{(6)}$ trading off $a_O$ against $b_O$. Because the adjoint sensitivity ratio $(\partial F/\partial \alpha_i)/(\partial F/\partial \theta_i)$ decreases smoothly from $\approx 1.35$ near $x = 0.38$ to $1.00$ at $x = 0.50$, assigning each density row $p_i$ its optimal frontier line (7 contiguous monotonic segments from $O^{(6)}$ at $x = 0.34$ down to $O^{(0)}$ at $x = 0.50$) strictly lowers the terminal diagonal exponent.
2. **Exact-Crossing `From I to O` (`theta(X) == log(1/X)`)**:
   In `From I to O`, the red coefficient is $\max(\theta(X), \log(1/X))$. Choosing $X$ on a $10^{-6}$ grid immediately below the crossing $\theta(X) = \log(1/X)$ eliminates crossing overshoot across all 7 frontier lines, and running $m = 512$ in Stage 3 cuts discretization error.
3. **Sharper Tangent Slope ($a - b = 15/1000$) and Unified `From O to I` Sweeps**:
   Lowering the inner-line slope from $35/1000$ (PR #1094) to $15/1000$ sits tighter against the concave off-diagonal envelope near $k \approx \ell$. Each `From O to I` stage runs a single unified Multi-O density sweep ($N = 1000$, $x \in [0.34, 0.56]$) and certifies contiguous endpoint inequalities across 21 intervals covering $[0, \mathrm{cap}]$, where the steepest frontier line $O^{(6)}$ cuts $\mathrm{cap}$ from $0.2107$ (Stage 1) down to $0.1506$ (Stage 3):
   - Stage 0: Exact replay of Gu Proposition `prop:offdiag` (26 intervals) certifying $I_0 = (72/100, 525/1000)$ and $O_0 = (1066/1000, 32002/100000)$.
   - Stage 1: $O_0 \to I_1 = (623505/10^6, 608505/10^6)$ (21 intervals, $\mathrm{cap} = 2107/10^4$) $\to O_1$ (7 lines, $m = 192$).
   - Stage 2: $O_1 \to I_2 = (622802/10^6, 607802/10^6)$ (21 intervals, $\mathrm{cap} = 1525/10^4$) $\to O_2$ (7 lines, $m = 256$).
   - Stage 3: $O_2 \to I_3 = (622700/10^6, 607700/10^6)$ (21 intervals, $\mathrm{cap} = 1506/10^4$) $\to O_3$ (7 lines, $m = 512$).
4. **Fine Multi-O Diagonal Recursion ($N = 6000$)**:
   Stage 4 runs the Multi-O diagonal recursion on $p_i = 1 - i/6000$ for $i = 2040, \dots, 3000$ (961 rows, 320,268 weight increases, 7 contiguous O-line segments) with quadratic seed curve $s_i = \min(x_i - 2/1000, \frac{69}{200} + \frac{2}{5}(p_i - \frac{1}{2}) - \frac{1}{2}(p_i - \frac{1}{2})^2)$, yielding exact terminal exponent $F = 614875635953789 / (5 \cdot 10^{14})$.

## Verification and Artifacts

Run the standalone zero-dependency, zero-float verifier:

```bash
python3 -W error verify_c17a_v2.py
```

- Pure Python 3 standard library (`fractions`, `json`, `os`, `time` with integer `monotonic_ns`).
- AST audit: `0` float literals, `0` float calls, `0` floating-point module imports, `0` `assert` statements.
- Two-sided outward-rounded integer fixed-point arithmetic (scale $10^{15}$) for all density steps, certifying both scalar inequalities of `lem:ub-step` with two-sided bounds $z_{\mathrm{lo}} \le z_{\mathrm{true}} \le z_{\mathrm{hi}}$, cross-checked against an independent 40-term `Fraction` atanh engine.
- Dual independent zero-float exponential certification of $e^F < 3420378687/10^9$ via both `log_hi_q_indep(1 / TARGET)` and a 20-term halved-argument Taylor enclosure `exp_enclosure(F)` ($e^F \in [3.420378686212919, 3.420378686212920]$).
- Planted negative controls rejected: **8/8** (too-small target under both `log_hi_q_indep` and `exp_enclosure`, tampered Gu baseline `O0`, interval coverage gap in `O -> I`, invalid `cap`, over-tightened `I3`, backward density edge in sweep, `advance` `den <= 0`, and `advance` `r * zn_hi > wn * (1 - x) * (1 - r)`).
- Verified runtime: **12.006s** on Apple Silicon (`python3 -W error`, exit code `0`, zero warnings).

### SHA-256 Checksums

- `verify_c17a_v2.py`: `1bac7c711a46919b5e4f809add2a672bad04edfc9102cc8b7b2afd7a4b807d94`
- `cert_c17a_v2.json`: `737c930973a702e0f9acb46d9e5e62cd080b4084efd59255247030a8ae7b0173`
