# C_10b (Complex Grothendieck Constant) Upper Bound v2

Certified upper bound:

- Exact rational bound: `C_10b < 1404897 / 1000000 = 1.404897`
- Tight 15-decimal certified enclosure: `C_10b <= 1.404896966811419`
- Gain over live record (`1.404897763517925 < 1.4048978`, [Tir2026-10b]): `-7.967e-7` (rational `-8.0e-7`)
- Gain over PR #1046 (`1.40489741468621`, d3lefts): `-4.479e-7` (rational `-4.147e-7`)

## Construction

A 21-branch convex combination of complex Gaussian rounding branches:

- **19 `RealRho` branches** (all strictly positive weight, all certified from scratch):
  - Main dominant family (`P0_a`, `P0_b`, `P0_c`, combined weight `~0.9850`, degree 4, `R = 1.618`, `K = 63`)
  - Secondary cancellation family (`P1_a`, `P1_b`, `P1_e`, `RealRho2`, `P2_a`, `P2_c`, `RealRho5`)
  - Nine targeted 3-term `RealRho` residual-cancellation branches (`d in {10, 17, 18, 20, 21, 22, 23, 24, 31}`)
- **2 Lean-proved `ZeroQuad` branches** (`ZeroQuad0`, `ZeroQuad1`) from [Du2026-10b], preserved byte-for-byte with their certified dyadic-`2^80` tables and tails.

Every `RealRho` branch is independently verified from scratch in exact integer, `Fraction`, and outwardly-rounded dyadic-`2^80` arithmetic:

1. `pi` is certified via Machin's identity (`pi = 16*atan(1/5) - 4*atan(1/239)`) using exact alternating rational Taylor series.
2. Exact L1 contraction check (`sum |c_d| <= 1`) and exact `M_P >= sum |c_d| R^d`.
3. Exact adaptive 2nd-order Taylor sphere cover over `[0, pi_hi]` certifying `Re(z * P(z)^2) <= B < 1` on `|z| = R` (2,458 certified intervals total across all 19 `RealRho` branches).
4. Exact Cauchy tail inequality `((pi_hi / 4) * M_P)^2 <= (1 - B) * (tail * R^K * (R - 1))^2`.
5. Exact sparse dyadic-`2^80` Horner evaluation of `f_P(z) = (pi/4) * P(z) * sum_{m=0}^K a_m (z * P(z)^2)^m`.
6. Exact rational mixture lower bound `net_lb = Q_0_lo - sum_{r>=1} |Q_r|_ub - sum_b w_b * tail_b`, certifying `net_lb * (1404897 / 1000000) > 1`.

## Verification

Run the standalone pure-stdlib zero-float verifier:

```bash
python3 -W error verify_c10b_v2.py
```

Expected output:

- Exit code `0`, zero warnings, AST-verified zero floats (`0` float literals, `0` `float()` calls, `0` `math`/`decimal`/`numpy`/`scipy` imports)
- Runtime: `~4.9s`
- Negative controls: `7/7 REJECTED` (weight sum mismatch, negative weight, L1 violation, sphere cover failure, Cauchy tail failure, inverted dyadic interval, over-tight target UB `1.404896`)
- Certificate file: `c10b_v2_cert.json` (`32,374` bytes, SHA-256 `69fa1fa7399b7fbe37eb2d4e6a48e5f2eb5d19e65ab4c3c3a0d944e55ff31595`)
