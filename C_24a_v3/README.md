# Komlos Discrepancy Constant C_24 Upper Bound (v3, Octic Log-Concave Fiber)

## Certified Result

Unconditional all-dimension upper bound for every $d \ge 1$, every $n \ge 1$, and every $v_1, \dots, v_n \in \mathbb{R}^d$ with $\|v_j\|_2 \le 1$:

- **Sharp octic record (strictly breaks the entire 3-parameter sextic variational barrier)**:
  $$C_{24} \le C_* = \frac{1709580796287098611}{250000000000000000} = 6.838323185148394444$$
- **Clean 13-decimal record**:
  $$C_{24} \le C_{\text{clean}} = \frac{34191615925742}{5000000000000} = 6.8383231851484$$

### Exact Comparison vs Prior Bounds

| Benchmark | Exact Rational | Decimal | Improvement by $C_*$ |
| --- | --- | --- | --- |
| Live `constants/24a.md` (`[TirC24a2026]`, quadratic) | `341916161 / 50000000` | `6.83832322` | `-3.4851605556e-8` |
| PR #1061 (quartic) | `34191615926 / 5000000000` | `6.8383231852` | `-5.1605556e-11` |
| Open PR #1112 (`C_24a_v2`, sextic) | `34191615925743 / 5000000000000` | `6.8383231851486` | `-2.05556e-13` |
| Exact 3-parameter sextic variational limit | irrational | `6.83832318514839445017...` | `-6.17e-18` (strictly broken, proved by `NC2`) |
| **This record (`C_24a_v3`, octic clean)** | **`34191615925742 / 5000000000000`** | **`6.8383231851484`** | beats PR #1112 by `-2.0e-13` |
| **This record (`C_24a_v3`, octic sharp)** | **`1709580796287098611 / 250000000000000000`** | **`6.838323185148394444`** | within `+5.92e-19` of all-log-concave limit |
| Exact infinite-dimensional all-log-concave limit on `(-3, 3)` | irrational | `6.83832318514839444341...` | matches to 18 significant digits |

## Method

1. **Octic (degree-8) even log-concave fiber potential on `(-3, 3)`**:
   $$V(s) = c_1 s^2 + c_2 s^4 + c_3 s^6 + c_4 s^8,$$
   with exact rational coefficients
   $$c_1 = \frac{3072247736}{10^{11}}, \quad c_2 = \frac{7327939}{10^{12}}, \quad c_3 = -\frac{116524}{10^{13}}, \quad c_4 = \frac{19835}{10^{15}},$$
   and fiber density $w_V(s) = Z_V^{-1} e^{-V(s)}$ on `(-3, 3)`. The verifier certifies $V''(s) \ge 0.06141663 > 0$ on `[-3, 3]` (strict convexity) and $V(3) \le 0.277088 < \pi/2$ (uniform log-ratio cap $|\kappa| < \pi/2$).
2. **Zero-Defect All-Dimension Weighted Cosine-Gaussian Dominance (`E == 0`)**:
   By strict convexity and evenness of $V$, for all $s_1, s_2 \in (-3, 3)$ with $|s_1 - s_2| = t = \frac{2C}{\pi} r > 0$,
   $$\gamma = \frac{|\kappa|}{r} < \beta_V(r) := \frac{2C}{\pi} \frac{V(3) - V(3 - t)}{t},$$
   evaluated via the exact degree-7 factored secant polynomial in $u = 3 - t$. Across 12 rational cells covering `[0, 3*pi/C]`, the zero-float verifier certifies `POS_LB / NEG_UB >= 1.3562 > 1` everywhere, eliminating the all-dimension Fourier defect identically (`E == 0`).
3. **Exact 1D Reduction via Order-6 Taylor-Moment Expansion + Backward-Recurrence FTC Moments + 10th-Order Midpoint Jet Quadrature**:
   Writing $V(s) = c_1 s^2 + \Delta(s)$ with $\Delta(s) = c_2 s^4 + c_3 s^6 + c_4 s^8$, the verifier certifies $c_2 \ge 0$, $c_3 \le 0$, $c_4 \ge 0$, $6 c_3 + 72 c_4 \le 0$, and $4 c_2 + 54 c_3 \ge 0$, so $0 \le \Delta'(s) \le 4 c_2 s^3 \le 108 c_2$ on `[0, 3]`, giving $|\delta(s_1, s_2)| \le \delta_{\max} := \frac{C}{\pi}(108 c_2)$.
   Expanding $\Phi(u_0 + \delta)$ to order 6 integrates $s_2$ analytically via Gaussian moments $I_m(a(s), b(s)) = \int_{a(s)}^{b(s)} u^m \phi(u)\, du$. To eliminate upward $(m-1)!!$ recurrence blowup up to $m = 47$, $I_m(a_0, b_0)$ is computed by downward (backward) recurrence from $M_{\text{top}} = M + 48$ (seeded by $|I_m| \le U^{m+1}$ using $2/\sqrt{2\pi} < 1$), while all higher jet derivatives $k \ge 1$ are computed directly via the Fundamental Theorem of Calculus: $\frac{d}{dt} I_m(a(s+t), b(s+t)) = b_1 b^m \phi(b) - a_1 a^m \phi(a)$.
   Using the elementary bound $|\Phi^{(7)}(\xi)| = |H_6(\xi)| \phi(\xi) \le 50$ (from $|t^3 - 15 t^2 + 45 t - 15| \le 120(1 + t/2 + t^2/8 + t^3/48) \le 120 e^{t/2}$ and $\sqrt{2\pi} > 12/5$), the total order-6 truncation error is rigorously bounded by $\frac{5}{84} \delta_{\max}^7 \le 2.7 \times 10^{-21}$.
   Outer 1D integrals are certified in outward-rounded pure-integer interval arithmetic at scale `S = 10^42` using 10th-order midpoint jets (`jlen = 11`) for $Z_V, I_0$ and per-order adaptive midpoint jets for $I_{\text{corr}}$:
   - At $C_{\text{clean}} = 6.8383231851484$: $h^*_{\mathrm{Gauss}} \in [2.000000000000000294, 2.000000000000001068] > 2$ (margin $\ge +2.94 \times 10^{-16}$).
   - At $C_* = 6.838323185148394444$: $h^*_{\mathrm{Gauss}} \in [2.0000000000000000000493, 2.0000000000000000000915] > 2$ (margin $\ge +4.93 \times 10^{-20}$).

## Verification & Checksum

```bash
python3 -W error verify_c24a_v3.py
```

- File: `verify_c24a_v3.py`
- SHA-256: `7a99e59379ccfb9304c05fc40845feda7eaf8ec27b79dfc8336fd547b7586418`
- Pure Python 3 standard library (`sys` only), `0` AST float literals, `0` `float()` calls, `0` raw `/` divisions, `0` `assert` statements, `0` warnings under `-W error`.
- Runtime: `13.9 s`.
- `2/2` historical calibrations (`AS2026`, `TirC24a2026`) and `8/8` planted-error negative controls (`NC1`-`NC8`, with `NC1`-`NC4` strictly certified `< 2`) verified.
