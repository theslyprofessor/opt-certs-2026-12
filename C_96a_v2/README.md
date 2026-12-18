# Caccetta-Haggkvist Directed Triangle Constant: C_96a < 84599/250000 = 0.338396

Pure Python standard-library zero-float exact rational order-6 flag-algebra
certificate establishing `C_96a < 84599/250000 = 0.338396` for all finite `n >= 1`
(using the published `[CKLS2015]` feedback-arc bound `beta = 1077/1250 = 0.8616`).

## Comparison vs Prior Records

| Bound | Exact Rational | Reference | Delta vs New |
| ----- | -------------- | --------- | ------------ |
| `0.3385`* | `677/2000` | `[Xia2026b]` | `-1.04e-4` (`-13/125000`) |
| `0.33841`* | `33841/100000` | `[NW2026-96a]` | `-1.4e-5` (`-7/500000`) |
| `0.3384`* | `423/1250` | `[Tir2026-96a]` | `-4.0e-6` (`-1/250000`) |
| `0.3383996`* | `845999/2500000` | `[NW2026-96ab]` | `-3.6e-6` (`-9/2500000`) |
| **`0.338396`** | **`84599/250000`** | **This certificate (`C_96a_v2`)** | **0 (new record)** |

## Mathematical Method

Builds on Xiang's exact-rational globally affine-monotone order-6 flag-algebra
framework (`[Xia2026b]`, 6,583 unlabelled 6-vertex triangle-free oriented
graphs, `caccetta-haggkvist-f6-exact-cholesky-v1` format):
- Jointly re-optimizes via HiGHS interior-point LP (with all 6,583 global
  negative-slope constraints enforced):
  - All 1,429 unconstrained signed out-regularity multipliers (`out_reg_b`);
  - All 4,549 nonnegative order-6 induction weights (`lin_f6_nz`, 478 active);
  - All 36 SOS+F5 PSD block scalings (`L_f6_sos`, `L_f5_lam`) and all 148
    individual Cholesky-column scalings across the 7 Volec weighted-SOS blocks
    (`L_f6_wsos`), preserving exact integer lower-triangular Cholesky factors
    `L_int` with `L_int[i][i] >= 1`;
  - All 242 CKLS feedback-arc AM-GM cones via a 5-ray Cauchy-Schwarz inner
    approximation of `4*p*w >= mu^2` (collapsing to 4 active cones: 2 in
    `ckls_g2` and 2 in `ckls_g3`, with `lin_f5_nz = 0` needed).
- Rounds all Cholesky factors, multipliers, induction weights, and cone
  parameters (`mu = min(round(mu), isqrt(4*p*w))`) to exact integers over
  `D_L = 10^6`, `D = 10^12`.

## Verification

```bash
python3 -W error verify_c96a_v2.py
```

Verified facts (pure Python 3 stdlib, `0` AST float literals/calls, `0`
`assert` statements, `~17s` runtime):
- 43/43 PSD blocks pass exact rational `LDL^T` and Sylvester leading-principal-minor
  positive-definiteness (`min D_i = 0.00001410`).
- 4/4 active CKLS cones pass exact integer `4*p*w >= mu^2` and nonnegativity.
- 3/3 adversarial out-regular graphons (`iter-C4`, `G8^wt`, `iter-G5`) satisfy
  all 1,429 out-regularity identities identically (`== 0`), `F(c_g, r_g) >= 0`,
  and `F(c*, r_g) < 0`.
- All 6,583 graphs in `F_6` satisfy `F(84599/250000, H) < 0`
  (`max = -0.00312205` at `H_2423`, `violations = 0`) and
  `F'(c, H) < 0` (`max = -0.00138279` at `H_6549`, `violations = 0`), with
  `F''(c, H) == 0` identically (global affine monotonicity for all
  `c >= 84599/250000`).
- 6/6 planted-error negative controls rejected.

## SHA-256 Checksums

```text
4f9891893cfb63fddd826c06f58d87450ad13995d978e13cc5059cbbf08160d6  cert_c96a_v2.json.gz
6ae33dffdedb2f21d28abc1be6a9cbde1daa0b4c0025854c44a5de848a796967  f6_basis_graphs.json.gz
b934b9792779541246b33c732acc0115443a21e54d83cbf8efa4d1f5c57847d1  verify_c96a_v2.py
```
