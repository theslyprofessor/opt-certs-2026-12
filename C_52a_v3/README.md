# C_52a (Random 3-SAT Satisfiability Threshold, Lower Bound): C_52a >= 3563/1000 = 3.563

## Record Summary

We rigorously certify the lower bound

$$C_{52} \ge \frac{3563}{1000} = 3.563$$

for the random 3-SAT satisfiability threshold in the proper-clause with-replacement model (`teorth/optimizationproblems` Constant `52a`), via the one-split two-pool exact free-exterior collapse ($K_1 = 14, D_1 = 124$ Phase-1 Poisson-exterior ODE; exact linear-contraction Split #1 into conditionally independent uniform pools $\mathcal{A}, \mathcal{B}$; $K_A = 4, K_B = 8, D_2 = 349$ Phase-2 desingularized $\tau$-time ODE; pure 2-SAT bicycle endgame; Friedgut sharp-threshold transfer).

### Comparison Against Prior Bounds

| Bound | Reference | Delta vs New Record (`3.563`) |
| --- | --- | --- |
| `3.52` | `[HS2003]`, `[KKL2003]` | `+0.043` |
| `711/200 = 3.555` | `[Iqb2026p]` | `+0.008` |
| `889/250 = 3.556` | `[Tir2026-52a]` | `+0.007` |
| `3.5575` | `[NW2026-52a]` | `+0.0055` |
| `3561/1000 = 3.561` | `[Tir2026-52a-v2]` (live) | `+0.002` |
| **`3563/1000 = 3.563`** | **This bundle (`C_52a_v3`)** | **New record** |

## What Improved

In `[Tir2026-52a-v2]`, five of the 16 schedule parameters in `opt_exact_v2.c` saturated against artificial optimization bounds (`p1_np >= 0.0080`, `p1_lp_ratio <= 3.0`, `p2_np >= 0.0011`, `p2_lp_early <= 1.5`, `p2_lp_mid <= 4.0`). Relaxing the non-stiff parameters (`p1_np = 0.00551`, `p1_lp_ratio = 3.432`, `p2_np = 0.000862`, `p2_lp_early = 2.189`, `m3_split = 1.3645`) while keeping the non-stiff mid-phase pure-literal ceiling (`p2_lp_mid = 3.98 <= 4.0`) and retuning the adjoint shadow-price curve (`lam_p2B = (-0.838, -4.071, -3.691)`, `bonus_deg = 3.191`, `bonus_aA_aB = 0.601`) advances the certified density by `+0.002` (`3.561 -> 3.563`) while simultaneously *improving* the peak spectral-radius margin (`0.998637 <= 0.999`, margin `0.001363` vs `v2`'s `0.001152`) and lowering the endgame 2-SAT spectral radius (`0.749378 <= 0.80` vs `v2`'s `0.776337`).

## Certified Quantities

- **Density**: `c = 3563/1000 = 3.563`
- **Phase 1** (`R1 = 172` rounds, `4,816` steps, 106-bit Double-Double Taylor-10):
  - `max rho_1_hi = 0.601200 <= 999/1000` (margin `0.398800`)
  - Split #1 enclosure: `m3 = 1.364472374878` (`rad = 1.11e-15`), `m2 rad = 2.22e-16`, `mu1 rad = 1.78e-15`, `E1 rad = 3.33e-16`
  - Exact Split #1 conservation interval: `[-3.908e-14, 3.819e-14]` (contains `0`)
  - Runtime: `25.26s` (8 threads)
- **Phase 2** (`R2 = 143` rounds, `493` chunked 2x2 Perron certificates, `25,048` steps, `392` blocks, $\tau$-time Taylor-8 / Taylor-4):
  - `max rho_2_hi = 0.998637 <= 999/1000` (margin `0.001363`, peak at round `r = 92`)
  - `min det(I - M_hi) = 0.001484 >= 1/1000000`
  - Strict transverse `sAB` monotonicity verified across all `143` rounds (`sAB_end = 0.04746`)
  - Final 349-dim enclosure max radius: `7.851e-07`
  - Runtime: `574.78s` (8 threads; total C11 certification `600.04s`)
- **Endgame pure-2-SAT bicycle bound** (`p2B := 1`):
  - `rho_end_hi = 0.749378 <= 4/5 = 0.80` (margin `0.250622`)
- **Exact rational Poisson exterior tail bounds** (`lam = 3 * 3563/1000`):
  - `H = 48 < 10^-13`, `H = 60 < 10^-21`

## Verification

```bash
# 1. Exact rational Perron + schema + AST zero-float/zero-assert + 8/8 negative controls (0.061s):
python3 -W error verify_c52a_v3.py

# 2. Full 106-bit Double-Double continuous-time interval-ODE replay (~10m on 8 threads):
cc -O3 -pthread verify_52a_exact_v3.c -lm -o verify_52a_v3
./verify_52a_v3 --threads=8 cert_52a_schedule.json cert_52a_perron.json
```

## Files

- `verify_c52a_v3.py`: standalone AST-audited zero-float, zero-assert Python 3 stdlib verifier (`8/8` negative controls rejected, `0.061s`).
- `verify_52a_exact_v3.c`: standalone 106-bit Double-Double interval-ODE C11 verifier.
- `cert_52a_schedule.json`: exact rational Phase-1/Phase-2 schedule (`172 + 143` rounds).
- `cert_52a_perron.json`: exact integer 2x2 Perron certificates (`493` chunks + endgame + Split #1).
- `opt_exact_v3.c`: exact-marginal schedule optimizer and exporter.
- `README.md`: proof summary and verification instructions.
