# C_52a (Random 3-SAT Satisfiability Threshold, Lower Bound): C_52a >= 3561/1000 = 3.561

## Record Summary

We rigorously certify the lower bound

$$C_{52} \ge \frac{3561}{1000} = 3.561$$

for the random 3-SAT satisfiability threshold in the proper-clause with-replacement model (`teorth/optimizationproblems` Constant 52a), via the one-split two-pool exact free-exterior collapse ($K_1 = 14, D_1 = 124$ Phase-1 Poisson-exterior ODE; exact linear-contraction Split #1 into conditionally independent uniform pools $\mathcal{A}, \mathcal{B}$; $K_A = 4, K_B = 8, D_2 = 349$ Phase-2 desingularized $\tau$-time ODE; pure 2-SAT bicycle endgame; Friedgut sharp-threshold transfer).

### Comparison Against Prior Bounds

| Bound | Reference | Delta vs New Record (`3.561`) |
| --- | --- | --- |
| `3.52` | [HS2003], [KKL2003] | `+0.041` |
| `711/200 = 3.555` | [Iqb2026p] | `+0.006` |
| `889/250 = 3.556` | [Tir2026-52a] (live) | `+0.005` |
| `3.5575` | PR #1042 (d3left, open) | `+0.0035` |
| **`3561/1000 = 3.561`** | **This bundle (`C_52a_v2`)** | **New record** |

## What Improved

Using exact marginal ODE sensitivities (`opt_exact_v2.c`) to rank non-pure `(aA, bA, aB, bB)` cells and their polarities by exact `(d(rho) + lam(p2B) * d(p2B)) / (-d(progress))` together with an earlier Split #1 (`m3_split = 1.3565` vs `1.1493`), optimized Phase-1 degree threshold (`i - (0.75 - 0.159*rho)*j`), and tuned pure-literal rates (`lp = 1.3 -> 4.0 -> 1.2`), we achieve `+0.005` higher density with fewer total rounds (`169 + 120 = 289` vs `190 + 167 = 357`) and virtually identical Phase-2 $\tau$-time length (`426.8` vs `424.3`).

## Certified Quantities

- **Density**: `c = 3561/1000 = 3.561`
- **Phase 1** (`R1 = 169` rounds, `2,872` steps, 106-bit Double-Double Taylor-10):
  - `max rho_1_hi = 0.604189 <= 999/1000` (margin `0.395811`)
  - Split #1 enclosure: `m3 = 1.356510271419` (`rad = 2.89e-15`), `m2 = 0.427764839909` (`rad = 6.66e-16`), `mu1 = 3.397018165882` (`rad = 2.66e-15`), `E1 = 0.939857329411` (`rad = 5.55e-16`)
  - Exact Split #1 conservation interval: `[-4.974e-14, 4.974e-14]` (contains `0`)
  - Runtime: `16.62s` (8 threads)
- **Phase 2** (`R2 = 120` rounds, `400` chunked 2x2 Perron certificates, `18,957` steps, `297` blocks, $\tau$-time Taylor-8 / Taylor-4):
  - `max rho_2_hi = 0.998848 <= 999/1000` (margin `0.001152`, peak at round `r = 70`)
  - `min det(I - M_hi) = 0.001309 >= 1/1000000`
  - Strict transverse `sAB` monotonicity verified across all `120` rounds (`sAB_end = 0.049583`)
  - Final 349-dim enclosure max radius: `9.392e-09`
  - Runtime: `336.05s` (8 threads; total C11 certification `352.67s`)
- **Endgame pure-2-SAT bicycle bound** (`p2B := 1`):
  - `rho_end_hi = 0.776337 <= 4/5 = 0.80` (margin `0.223663`)
- **Exact rational Poisson exterior tail bounds** (`lam = 3 * 3561/1000`):
  - `H = 48 < 10^-13`, `H = 60 < 10^-21`

## Verification Suite & Negative Controls

1. **Standalone zero-float pure-Python verifier** (`verify_c52a_v2.py`):
   - Command: `python3 -W error verify_c52a_v2.py`
   - Exit code: `0`, runtime `0.050s`
   - AST audit: `0` float literals, `0` `float()` calls, `0` `assert` statements
   - Planted-error negative controls: `8/8` rejected (`NC1..NC8`)
2. **C11 106-bit directed-rounding interval-ODE verifier** (`verify_52a_exact_v2.c`):
   - Build: `clang -O2 -Wall -Wextra -Werror -std=c11 verify_52a_exact_v2.c -lm -lpthread -o verify_52a_exact_v2`
   - Certify: `./verify_52a_exact_v2 cert_52a_schedule.json cert_52a_perron.json --threads=8` (exit code `0`)
   - Adversarial tamper suite: `./verify_52a_exact_v2 --self-test cert_52a_schedule.json --threads=8` (`12/12` rejected, exit code `0`, `1m20s`)
3. **Independent scratch RK4 ODE cross-check** (`analyze_52a.c`):
   - Split #1 `m3 = 1.356510271309` (matches interval enclosure to `1.1e-10`), `max_rho2 = 0.997860` (`<= 0.998848`), `end_rho = 0.776337`.

## SHA-256 Checksums

```
22a6179ef679a8652f16e4cf876006302e69e8f5e893a786aa1d864e5043fb46  cert_52a_schedule.json
8317ecb3308028ee041d43fe041a0854e91bbf1ef0275f03b35c3eb7927e1bad  cert_52a_perron.json
3dff1b6a06f9d9f1ec71bc744d37fbbd5030ca49fb00c6bd3603acb6fe91701c  verify_c52a_v2.py
c383504cbaa25d28a938019d4ced51245842e9c88c0ea0ae79cf4d149aa1c7a5  verify_52a_exact_v2.c
```
