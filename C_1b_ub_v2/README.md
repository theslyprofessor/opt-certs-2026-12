# Erdos Minimum Overlap Constant: `C_1b <= 0.380854836288325093`

Exact zero-float certificate proving

$$C_{1b} \le \frac{846374866367561240449457720596957057}{2222303055452906225011052428906201088} = 0.3808548362883250926678449\ldots < 0.380854836288325093$$

via 5-pass residual-space capped-simplex projected L-BFGS refinement on $N = 219{,}136 = 4 \times 54{,}784$ equal cells of $[-1, 1]$ with denominator $D = 2^{53}$.

## Improvement Summary (vs live `teorth/optimizationproblems` `constants/1b.md`)

- **Live world record `[Sun2026-1b]`** ($N = 54{,}784$, $D = 2^{46}$): `0.380854836288326878*` (exact `51658622214817212327091885893989 / 135638614224420545960147242975232 = 0.3808548362883268774458508...`)
- **Prior `[Tir2026-1b-v3]`** ($N = 3{,}506{,}176$, $D = 2^{53}$): `0.380854886788634440*`
- **New certified bound (`C_1b_ub_v2`, $N = 219{,}136$, $D = 2^{53}$)**:
  - Reduced exact fraction: `846374866367561240449457720596957057 / 2222303055452906225011052428906201088`
  - Decimal expansion: `0.3808548362883250926678449...`
  - Rounded-up 18dp bound: `0.380854836288325093` (`380854836288325093 / 1000000000000000000`)
  - **Strict improvement over `[Sun2026-1b]`**: `1.78477800586453e-15` (`3966317615737890158719 / 2222303055452906225011052428906201088`)

## Mathematical Reduction

For any piecewise-constant step function on $N$ equal cells of $[-1, 1]$ (cell width $2/N$) with integer heights $0 \le H_i \le D$ and exact unit mass $2 \sum_{i=0}^{N-1} H_i = N D$:
- Set $f(t) = H_i / D$ on $[-1 + 2i/N, -1 + 2(i+1)/N)$ and $g(t) = 1 - f(t)$ on $[-1, 1]$, extending both $f, g$ by zero outside $[-1, 1]$.
- Then $f, g : [-1, 1] \to [0, 1]$, $f + g = 1$ on $[-1, 1]$, and $\int_{-1}^{1} f(t)\,dt = \frac{2}{N D} \sum_{i=0}^{N-1} H_i = 1$.
- The overlap function $\Phi(x) = \int_{-1}^{1} f(t)\,g(x + t)\,dt$ is continuous on $[-2, 2]$, vanishes at $x = \pm 2$, and is affine between consecutive grid shifts $x_k = 2k / N$ for $-(N - 1) \le k \le N - 1$.
- At each interior grid shift $x_k = 2k / N$,
  $$\Phi(2k / N) = \frac{2}{N D^2} S(k), \qquad S(k) = \sum_{\substack{0 \le i < N \\ 0 \le i + k < N}} H_i (D - H_{i + k}).$$
  Equivalently, with $T(k) = S(-k) = \sum H_i (D - H_{i - k})$, the global supremum over $x \in [-2, 2]$ is attained at an interior grid shift:
  $$C_{1b} \le \sup_{x \in [-2, 2]} \Phi(x) = \frac{2 \max_{|k| < N} T(k)}{N D^2} = \frac{2 M}{N D^2}.$$

## Construction Method & Attribution

Warm-started by exact 4x piecewise-constant upsampling of the MIT-licensed `N = 54,784` (`D = 2^46`) witness `1b.bin.gz` of `[Sun2026-1b]` to `N = 219,136` (`D = 2^53`, `H[4i + r] = H_sun[i] << 7`), preserving exact mass and exact overlap, then refined with 5 passes of residual-space capped-simplex projected L-BFGS (LogSumExp continuation $\beta \in [10^{14}, 3 \times 10^{17}]$, Kahan-compensated capped-simplex projection, exact mass-preserving integer rounding).

Inherited MIT attribution is retained from the upstream witness lineage: `[Sun2026-1b]`, `[Qua2026]`, and `[Cor2026]`.

## Witness & Digests

- Compressed witness: `witness_c1b_n219136.i64le.xz` (`345,284` bytes)
  - Compressed SHA-256: `0bb323bf33e7def6eb487d5ebcebcf29e1e72c3d133b58b691600746783ce2f5`
  - Decompressed `int64le` SHA-256 (`1,753,088` bytes): `fbdabc2de36de44a896987e2be948242271499f9be8ee92aef5c40afc6c0a615`
- Exact witness invariants:
  - `N = 219,136`, `D = 2^53 = 9,007,199,254,740,992`
  - `min(H) = 0`, `max(H) = 9,007,199,254,740,992`, `zeros = 41,081`, `ones = 670`
  - `2 * sum(H) == N * D`
  - `M = 3,385,499,465,470,244,961,797,830,882,387,828,228` at unique interior shift `k_T = -47,600` (`k_S = +47,600`, `ties = 1`)

## Independent Zero-Float Verification

Run the standalone pure-Python 3 stdlib verifier:

```bash
python3 -W error -O -I verify_c1b_ub_v2.py
```

- Pure Python 3 standard library only (`int`, `fractions.Fraction`, exact integer `decimal` NTT).
- Self-checked AST hygiene: `0` float literals, `0` `float()` calls, `0` `math` imports, `0` `assert` statements.
- Checks both compressed and decompressed SHA-256 digests, verifies `0 <= H_i <= D` and `2 * sum(H) == N * D`, computes all `438,271` exact integer overlap shifts via carry-free base-10 Kronecker multiplication with polynomial identity checks, re-sums the deciding peak shift and adjacent shifts directly in $O(N)$ integer arithmetic, calibrates against `[Sun2026-1b]` and `[Tir2026-1b-v3]`, and rejects `8/8` planted-error negative controls in **~1.03s**.
