# C_16a (Brezis-Gallouet-Wainger Remainder Constant on T^2): 120-Digit Certified Two-Sided Enclosure

## Certified Result

$$
\text{LB} < C_{16a} < \text{UB}
$$

with exact 120-digit rational endpoints (width $= 10^{-120}$, raw binary interval width $< 2^{-400}$):

- **Certified Lower Bound (`LB`)**:
  `2.156225528154212956122778645481081017276197628895305645140199072564676242349878621679492113440099593925460645412571684020`
  (`2156225528154212956122778645481081017276197628895305645140199072564676242349878621679492113440099593925460645412571684020 / 10^120`)
- **Certified Upper Bound (`UB`)**:
  `2.156225528154212956122778645481081017276197628895305645140199072564676242349878621679492113440099593925460645412571684021`
  (`2156225528154212956122778645481081017276197628895305645140199072564676242349878621679492113440099593925460645412571684021 / 10^120`)
- **Explicit Peak Parameter (`mu_0`)**:
  `12211047051364752375379767635903839093585732246686806446690613616 / 10^65`

## Comparison vs Live `constants/16a.md`

| Record | Lower Bound | Upper Bound | Width |
|---|---|---|---|
| Live `[Du2026-16a]` (50-digit two-sided) | `2.15622552815421295612277864548108101727619762889530` | `2.15622552815421295612277864548108101727619762889531` | `10^-50` |
| Live `[Tir2026-16a]` (80-digit LB) | `2.15622552815421295612277864548108101727619762889530564514019907256467624234987862` | (none) | (one-sided) |
| **This work (`C_16a_v2`, 120-digit two-sided)** | `2.156225528154212956122778645481081017276197628895305645140199072564676242349878621679492113440099593925460645412571684020` | `2.156225528154212956122778645481081017276197628895305645140199072564676242349878621679492113440099593925460645412571684021` | **`10^-120`** |

- Strictly improves the `[Du2026-16a]` 50-digit lower bound by `+5.64514... x 10^-51` (+70 certified digits).
- Strictly improves the `[Du2026-16a]` 50-digit upper bound by `-4.35485... x 10^-51` (+70 certified digits).
- Strictly improves the `[Tir2026-16a]` 80-digit lower bound by `+1.67949... x 10^-81` (+40 certified digits).

## Proof Architecture

For zero-mean $u \in H^2(\mathbb{T}^2)$ with $\delta = \|\Delta u\|_2^2 / \|\nabla u\|_2^2 \ge 1$, Cauchy-Schwarz yields for every $\mu > 0$:

$$
L(\delta) \le H(\delta, \mu) := \frac{1}{\pi}(1 + \mu \delta) G(\mu) - \ln\delta - \ln(1 + \ln\delta),
\qquad G(\mu) := \sum_{k \in \mathbb{Z}^2 \setminus \{0\}} \frac{1}{|k|^2(1 + \mu |k|^2)}.
$$

The domain $\delta \in [1, \infty)$ is partitioned into four overlapping/contiguous regions:

1. **Peak region $[\delta(\mu_b), \delta(\mu_a)] \supset [3.8, 4.0]$ with $[\mu_a, \mu_b] = [118/1000, 130/1000]$**:
   - Using $\widetilde{L}(\delta(\mu)) = H(\delta(\mu), \mu)$ where $\delta(\mu) = S_2(\mu)/S_1(\mu)$, we certify $\widetilde{L}''(\delta(\mu)) \le -0.001972 < -1/1000$ across 48 uniform subintervals in 128-bit outward-rounded integer intervals (using exact monotonicity of $G, S_1, S_2, \delta, G''$ and a finite 8-fold symmetric partial-sum lower bound on $S_3(\mu)$ at radius $45$).
   - At the explicit 65-digit rational $\mu_0 \in (\mu_a, \mu_b)$, we evaluate $S_0(\mu_0), S_1(\mu_0), S_2(\mu_0), \delta_0, \widetilde{L}(\delta_0), \widetilde{L}'(\delta_0)$ in 480-bit outward-rounded integer-interval arithmetic via exact 1D Poisson row summation, alternating binomial tails ($n_0 = 220, j_{\max} = 44$), and sign-definite Euler-Maclaurin.
   - Strict concavity gives $\max_{\delta \in [\delta(\mu_b), \delta(\mu_a)]} L(\delta) \le \widetilde{L}(\delta_0) + \widetilde{L}'(\delta_0)^2 / (2c)$ with $c = 1/1000$, while the untruncated conditional extremal at $\mu_0$ gives $C_{16a} \ge \widetilde{L}(\delta_0)$.
2. **Left coarse dual cover $[1, 3.8]$**: 11 contiguous rational $\delta$-intervals with $\max H \le 2.1562107 < \text{LB}$ (convexity of $\delta \mapsto H(\delta, \mu)$ reduces each interval to its endpoints; $G(\mu)$ is bounded above via exact midpoint-integral row summation).
3. **Right coarse dual cover $[4.0, 2^{18}]$**: 28 contiguous rational $\delta$-intervals with $\max H \le 2.1562192 < \text{LB}$.
4. **Analytic tail $[2^{18}, \infty)$**: Choosing $\mu = 1 / (\delta \ln\delta)$ and bounding the row sum of $G(\mu)$ with $N = 2$ midpoint integration gives a strictly decreasing upper bound $\le 2.130276 < \text{LB}$ for all $\delta \ge 2^{18}$.

## Verification & Integrity

- **Verifier**: `verify_c16a_v2.py` (pure Python 3 stdlib, only `fractions.Fraction`)
- **Command**: `python3 -W error verify_c16a_v2.py` (exit code `0`, runtime `~2.0s`)
- **AST Audit**: `0` float literals, `0` float/eval calls, `0` `assert` statements
- **Negative Controls**: `8/8` planted-error controls rejected (`NC1`..`NC8`)
- **SHA-256 (`verify_c16a_v2.py`)**: `827a08c167e56817eb272087a0816d4f12396fba6b3ddc7b2e430ff380cb7dca`
