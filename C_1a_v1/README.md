# Sidon Autocorrelation Constant: `C_1a <= 1.502664611463058270`

Exact zero-float certificate proving

$$C_{1a} \le \frac{3165543769768904770870580505015756783616}{2106620296785186499979543140015961808081} = 1.5026646114630582691171326\ldots < 1.502664611463058270$$

via a 3-pass residual-space projected L-BFGS refinement on $N = 1{,}048{,}576 = 2^{20}$ equal cells on $[-1/4, 1/4]$ (4x fewer cells than the live record `[See2026-1a]`).

## Improvement Summary (vs live `teorth/optimizationproblems` `constants/1a.md`)

- **Live world record `[See2026-1a]`** ($N = 4{,}194{,}304$): `1.502664611473647731*` (exact `1.502664611473647730217216...`)
- **Prior `[Kang2026-1a]`** ($N = 524{,}288$): `1.502664611739461674*` (exact `1.502664611739461673103122...`)
- **New certified bound (`C_1a_v1`, $N = 1{,}048{,}576$)**:
  - Reduced exact fraction: `3165543769768904770870580505015756783616 / 2106620296785186499979543140015961808081`
  - Decimal expansion: `1.5026646114630582691171326...`
  - Rounded-up 18dp bound: `1.502664611463058270` (`150266461146305827 / 100000000000000000`)
  - **Strict improvement over `[See2026-1a]`**: `1.058946110e-11` (with 4x fewer cells)

## Mathematical Reduction

For any piecewise-constant nonnegative function
$$f(x) = \sum_{i=0}^{N-1} w_i \, \mathbf{1}_{[-1/4 + i/(2N),\; -1/4 + (i+1)/(2N))}(x)$$
supported on $[-1/4, 1/4]$ with integer heights $w_i \ge 0$ and $S = \sum_{i=0}^{N-1} w_i > 0$:
- $\int_{-1/4}^{1/4} f(x)\,dx = \frac{S}{2N}$.
- The self-convolution $g(t) = (f * f)(t) = \int_{\mathbb{R}} f(t-x) f(x)\,dx$ is continuous, supported on $[-1/2, 1/2]$, and piecewise linear with knots at $t_k = -\frac{1}{2} + \frac{k+1}{2N}$ ($0 \le k \le 2N - 2$) and $g(\pm 1/2) = 0$.
- At each interior knot $t_k$, $g(t_k) = \frac{1}{2N} \sum_{i+j=k} w_i w_j = \frac{(w * w)_k}{2N}$.
- Since a continuous piecewise-linear function attains its global maximum at a knot,
  $$C_{1a} \le \frac{\max_{-1/2 \le t \le 1/2} (f * f)(t)}{\left(\int_{-1/4}^{1/4} f(x)\,dx\right)^2} = \frac{2 N \max_{0 \le k \le 2N-2} (w * w)_k}{S^2} = \frac{2 N M}{S^2}.$$

## Construction Method

Warm-started from the published base $N = 1{,}048{,}576$ heights `transfer.txt.gz` of `[See2026-1a]` (before its two splitting stages, base exact score `1.502664611489642394...`), we run 3 passes of residual-space active-set projected L-BFGS (`opt_1m.c`, Apple Accelerate `vDSP_fft_zripD` RFFT for perturbation updates $2(w_0 * \delta) + \delta * \delta$ with exact 128-bit NTT/CRT baseline residuals $r_0[k] = -(M_0 - c_0[k])/M_0$, multi-stage LogSumExp continuation $\beta \in [5 \times 10^{10}, 2 \times 10^{15}]$), rounding and re-centering via exact 3-prime 60-bit NTT/CRT after each pass.

## Witness & Digests

- Compressed witness: `witness_c1a_n1048576.i64le.xz` (3.7 MB)
  - Compressed SHA-256: `b7f055ec76e1082c5f0f1097028833f5fcafc493c606c6126122af5a1c7c53fd`
  - Decompressed `int64le` SHA-256 (`8,388,608` bytes): `f37dc00c1f0064c3ef86a06ac4b8d25190d9b545b5f4df8cb5351a333200a608`
- Exact witness invariants:
  - `N = 1,048,576`
  - `min(w) = 140 >= 0`, `max(w) = 71,985,440,394,908,709`, `zeros = 0`
  - `S = 183,591,733,878,633,500,964`
  - `M = 24,151,182,325,507,391,135,182,041,206,480,078` at unique interior knot `k = 1,026,169` (`ties = 1`)

## Independent Zero-Float Verification

1. **Primary standalone pure-Python 3 verifier** (`python3 -W error verify_c1a_ub.py`):
   - Pure Python standard library only (`int`, `fractions.Fraction`, exact integer `decimal` NTT); AST-audited `0` float literals, `0` `float` calls, `0` `math` imports, `0` `assert` statements.
   - Verifies both compressed and decompressed SHA-256 digests, checks all $2N - 1 = 2{,}097{,}151$ interior knots via carry-free base-10 Kronecker squaring (verifying exact integer exponent, zero inexact/rounded flags, and both polynomial identities $\sum_k c_k = S^2$ and $\sum_k (-1)^k c_k = S_{\mathrm{alt}}^2$), re-sums the deciding knot $k = 1{,}026{,}169$ and its neighbors $k \pm 1$ directly in $O(N)$ pure-Python integer arithmetic, calibrates against `[See2026-1a]` and `[Kang2026-1a]`, and rejects `8/8` planted-error negative controls.
   - Runtime: **~2.9 seconds**.

2. **Independent disjoint-prime C99 NTT/CRT verifier** (`verify_c1a_ntt_disjoint.c`):
   - Zero floats, compiled with `clang -O3 -std=c99 -Wall -Wextra -Werror`.
   - Uses three 60-bit NTT primes (`576460753175838721`, `576460755189104641`, `576460756061519873`; product $> 1.91 \times 10^{53}$) completely disjoint from `opt_1m.c`, verifies `min(w) >= 0`, checks all $2{,}097{,}151$ knots, checks both polynomial identities $\bmod 2^{64}$, and re-sums `k = 1,026,169` directly in 128-bit integer arithmetic (**~2.1 seconds**).
   - Run: `xz -dc witness_c1a_n1048576.i64le.xz > /tmp/w1a.i64le && ./verify_c1a_ntt_disjoint /tmp/w1a.i64le`.
