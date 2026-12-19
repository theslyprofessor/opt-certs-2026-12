# Erdos Minimum Overlap Constant: `C_1b <= 0.380854886788634440`

Exact zero-float certificate proving

$$C_{1b} \le \frac{6770999828756424029819547100524133649}{17778424443623249800088419431249608704} = 0.3808548867886344397231597\ldots < 0.380854886788634440$$

via a 4-pass residual-space capped-simplex projected L-BFGS refinement on $N = 3{,}506{,}176 = 107 \times 2^{15}$ equal cells on $[-1, 1]$ (2x fewer cells than the live record `[See2026-1b]`).

## Improvement Summary (vs live `teorth/optimizationproblems` `constants/1b.md`)

- **Live world record `[See2026-1b]`** ($N = 7{,}012{,}352$, $D = 2^{53}$): `0.380854886788634458*` (exact `0.3808548867886344571756141...`)
- **Prior same-grid `[Sam2026n]`** ($N = 3{,}506{,}176$, $D = 2^{53}$): `0.380854886788635666*` (exact `0.3808548867886356654175482...`)
- **New certified bound (`C_1b_ub_v1`, $N = 3{,}506{,}176$, $D = 2^{53}$)**:
  - Reduced exact fraction: `6770999828756424029819547100524133649 / 17778424443623249800088419431249608704`
  - Decimal expansion: `0.3808548867886344397231597...`
  - Rounded-up 18dp bound: `0.380854886788634440` (`9521372169715861 / 25000000000000000`)
  - **Strict improvement over `[See2026-1b]`**: `1.745245e-17` (on 2x fewer cells)
  - **Strict improvement over `[Sam2026n]`**: `1.225694e-15` (same grid)

## Mathematical Reduction

For any piecewise-constant step function on $N$ equal cells of $[-1, 1]$ (cell width $2/N$) with integer heights $0 \le H_i \le D$ and exact unit mass $2 \sum_{i=0}^{N-1} H_i = N D$:
- Set $f(t) = H_i / D$ on $[-1 + 2i/N, -1 + 2(i+1)/N)$ and $g(t) = 1 - f(t)$ on $[-1, 1]$, extending both $f, g$ by zero outside $[-1, 1]$.
- Then $f, g: [-1, 1] \to [0, 1]$, $f + g = 1$ on $[-1, 1]$, and $\int_{-1}^{1} f(t)\,dt = \frac{2}{N D} \sum_{i=0}^{N-1} H_i = 1$.
- The overlap function $\Phi(x) = \int_{-1}^{1} f(t)\,g(x + t)\,dt$ is continuous on $[-2, 2]$, vanishes at $x = \pm 2$, and is affine (piecewise linear) between consecutive grid shifts $x_k = 2k / N$ for $-(N-1) \le k \le N-1$.
- At each interior grid shift $x_k = 2k / N$,
  $$\Phi(2k / N) = \frac{2}{N D^2} S(k), \qquad S(k) = \sum_{\substack{0 \le i < N \\ 0 \le i+k < N}} H_i (D - H_{i+k}).$$
  Equivalently, with $T(k) = S(-k) = \sum H_i (D - H_{i-k})$, the global supremum over $x \in [-2, 2]$ is attained at an interior grid shift:
  $$C_{1b} \le \sup_{x \in [-2, 2]} \Phi(x) = \frac{2 \max_{|k| < N} T(k)}{N D^2} = \frac{2 M}{N D^2}.$$

## Construction Method & Attribution

Warm-started by exact 2x block-averaging of the published `N = 7,012,352` witness `1b.i64le.gz` of `[See2026-1b]` down to `N = 3,506,176` (base exact value `0.38085488678863446405...`, only `+6.26e-18` above `[See2026-1b]`), then refined with 4 passes of residual-space capped-simplex projected L-BFGS (`opt_c1b_3p5m.c`, Apple Accelerate `vDSP_fft_zripD` RFFT for perturbation updates around exact 128-bit NTT/CRT baseline residuals $\rho_0[m] = -2(M_0 - C_0[m]) / (N D^2)$, LogSumExp continuation $\beta \in [10^{15}, 3 \times 10^{18}]$, Kahan-compensated exact capped-simplex projection, and exact mass-preserving integer rounding).

Inherited MIT attribution is retained from the upstream witness lineage: `[See2026-1b]`, `[Ari2026-1b]`, `[NW2026H3]`, `[Sam2026n]`, `[Sam2026l]`, `[Lee2026b]`, `[Barisser2026]`, `[Ivers2026b]`, `[Qua2026]`, and `[Cor2026]`.

## Witness & Digests

- Compressed witness: `witness_c1b_n3506176.i64le.xz` (12 MB)
  - Compressed SHA-256: `6285cff74e8bb15344ec5cc4beec30a92531a04767378655ad6ebc74faa4cd3f`
  - Decompressed `int64le` SHA-256 (`28,049,408` bytes): `306aa95ead06f80bbb4308bc78fec299a244592c38c280f335d9c5c2490ac0c1`
- Exact witness invariants:
  - `N = 3,506,176`, `D = 2^53 = 9,007,199,254,740,992`
  - `min(H) = 0`, `max(H) = 9,007,199,254,740,992`, `zeros = 669,369`, `ones = 267,030`
  - `sum(H) = 15,790,412,927,095,376,183,296 = (N / 2) * D` (`2 * sum(H) == N * D`)
  - `M = 54,167,998,630,051,392,238,556,376,804,193,069,192` at unique interior shift `k_T = +1,264,213` (`k_S = -1,264,213`, `ties = 1`)

## Independent Zero-Float Verification

1. **Primary standalone pure-Python 3 verifier** (`python3 -W error -O -I verify_c1b_ub.py`):
   - Pure Python standard library only (`int`, `fractions.Fraction`, exact integer `decimal` NTT); AST-audited `0` float literals, `0` `float` calls, `0` `math` imports, `0` `assert` statements.
   - Verifies both compressed and decompressed SHA-256 digests, checks `0 <= H_i <= D` and `2 * sum(H) == N * D`, computes all $2N - 1 = 7{,}012{,}351$ exact integer overlap shifts via carry-free base-10 Kronecker multiplication (verifying exact integer exponent, zero inexact/rounded flags, and both polynomial identities $\sum_m c_m = (ND/2)^2$ and $\sum_m (-1)^m c_m = P(-1) Q(-1)$), re-sums the deciding shift $k_T = +1{,}264{,}213$ and its neighbors $k_T \pm 1$ directly in $O(N)$ pure-Python integer arithmetic, calibrates against `[See2026-1b]` and `[Sam2026n]`, and rejects `8/8` planted-error negative controls.
   - Runtime: **~12.2 seconds**.

2. **Independent disjoint-prime C99 NTT/CRT verifier** (`verify_c1b_ntt_disjoint.c`):
   - Zero floats, compiled with `clang -O3 -std=c99 -Wall -Wextra -Werror`.
   - Uses three 60-bit NTT primes (`576460753175838721`, `576460755189104641`, `576460756061519873`; product $> 1.91 \times 10^{53}$) completely disjoint from `opt_c1b_3p5m.c`, verifies `0 <= H_i <= D` and exact unit mass, checks all $7{,}012{,}351$ shifts, checks both polynomial identities $\bmod 2^{64}$, and re-sums `k_T = +1,264,213` and `k_T +/- 1` directly in 128-bit integer arithmetic.
   - Run: `xz -dc witness_c1b_n3506176.i64le.xz > /tmp/w1b.i64le && ./verify_c1b_ntt_disjoint /tmp/w1b.i64le`.
