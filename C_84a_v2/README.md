# C_84a (Erdoes Planar Unit Distance Exponent) Lower Bound Certificate (v2)

## Result

$$C_{84} \ge \frac{104804804}{100000000} = \frac{26201201}{25000000} = 1.04804804$$

| Source | Lower Bound | Exact Rational | Delta vs Ours |
| ------ | ----------- | -------------- | ------------- |
| Live `constants/84a.md` (Brian Yu, SDP2026-84a-2) | `1.048048*` | `65503 / 62500` | `+0.00000004` (`+4.0e-8`) |
| Open PR #1090 (`d3lefts`) | `1.0480480000001255*` | `2096096000000251 / 2000000000000000` | `+0.0000000399998745` (`+3.99998745e-8`) |
| **This certificate (`C_84a_v2`)** | **`1.04804804`** | **`26201201 / 25000000`** | `0` |

## Mathematical Summary

This certificate reuses the Lean 4-verified degree-18 binary tower `(F_j, K_j, D_j)`, root-discriminant bound `ell` (`DirectWildDifferent.lean`), and Archimedean pair-overlap lower bound `normalizedPairOverlap >= 527059373 / 1000000` (`ProfileDirect/Overlap/CoarseLower.lean`) from `spiderduckpig/planar-unit-distances-1048048` (commit `8c5d817589d5ce0c64b8577347da6f4b0590650c`), none of which depend on the target exponent `1 + delta`.

All exponent-dependent analytic inequalities are re-certified at `delta = 48048040 / 10^9` using exact rational and 30-digit integer-scaled outward-rounded interval arithmetic (zero floats, zero asserts):

1. **Pair mass upper bound (`PairMassCell` method, `N = 28`)**: `normalizedPairMass(p) <= 67.243430847543`, tightening Brian Yu's `N = 15` bound (`67.243445901`).
2. **Width-2 marked shell at norm `729`**: `edge = 764 / 10^6`, `corner = 31 / 10^8`, giving extra gain `>= 0.000023925629` per degree.
3. **Width-1 split primes on `[3, 1690000]`**: `unitGain(x) = log(2) - delta*log(x) + log(1 - 1/x) > 0`.
4. **Two-piece width-0 shell on `(1690000, 64000000]`**: split at `q_mid = 9000000 = 3000^2` with side weights `42/(100 q)` on `[1300^2, 3000^2]` and `33/(100 q)` on `[3000^2, 8000^2]`, supporting uniform Euler budget divisor `C = 130000` (vs `123950`), with `shift_allowance = 1 / 10^11` and `seq_error = 1 / 10^11`.
5. **Conservative tail**: `cons_tail <= 0.000001297256` (vs `0.00000138`).
6. **Margin & auxiliary gates**: `margin >= +0.000000006475 > 27 * seq_error = 2.7e-10`; both `fourier_gap` and `auxiliary` hold strictly.

## Verification

```bash
python3 -W error verify_c84a_v2.py
python3 -O -W error verify_c84a_v2.py
```

- Runtime: `~0.25 s` (pure Python 3 stdlib, no external dependencies).
- AST self-audit: `0` float literals, `0` `float()` calls, `0` float-capable imports, `0` `assert` statements.
- Planted-error negative controls: `8/8` refused (`NC1`..`NC8`).

## Files and SHA-256 Checksums

| File | SHA-256 |
| ---- | ------- |
| `verify_c84a_v2.py` | `b2e667fa2cad2eb473cc9a343e036fcb1037a6902000e61491a399bce8dcd478` |
| `certificate_c84a_v2.json` | `4647924ff1a35fcd0f6df8ee0928b8e4d7c46f4a6ae6fcfe0e04323ee7f3c23f` |
