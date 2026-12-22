# Constant 50a (Quantum Max Cut) v2 Exact Rational Certificate

Standalone pure-Python 3 standard-library zero-float, zero-assert verifier and exact rational certificate proving the polynomial-time approximation ratio lower bound for Quantum Max Cut (`teorth/optimizationproblems` constant `50a`):

$$C_{50} \ge \frac{1564509}{2500000} = 0.6258036$$

strictly improving the live record `3129/5000 = 0.62580` (`[Iqb2026u]`, true curve infimum `0.625803448`) by `+9/2500000 = +3.6e-6` (and `+1.52e-7` above `[Iqb2026u]`'s true curve infimum; our certificate's 30k-point curve infimum is `0.6258038876`).

## Method

Stays strictly inside the same polynomial-time level-2 quantum Lasserre SDP inputs as `[Son2026-50a]` and `[Iqb2026u]` (star monogamy `[PT21, Eri50a2026b]`, degree-2 triangle positivity `s_{ij} + s_{ik} + s_{jk} >= -1` `[NW2026-50a]`, continuous piecewise-uniform threshold density on `(0, 1/2]` with zero-decoherence window `1 - z <= z_0`, and automatic Bell-singlet swap on `M = {e : z_e > 1/2}`), and expands the multi-`(kappa, frame, lambda)` mixture via breakpoint-complete cutting-plane LP (`4,790` candidate columns across `7` oblate parameters `kappa in {17/25, 137/200, 69/100, 139/200, 7/10, 73/100, 3/4}` and geometric threshold bins down to `10^-6`), discovering that shifting `~89%` of the mass onto intermediate oblate parameters `kappa = 137/200 = 0.685` and `kappa = 73/100 = 0.730` (35 active rational components, `weight_den = 10^8`) strictly lifts the global infimum across `s in [-1, 1/3]`.

## Verification

```bash
python3 -W error verify_c50a_v2.py --neg-controls
```

- Pure Python 3 stdlib only (`int` + `fractions.Fraction`).
- AST audit (`ast-zero-float-check.py` + built-in self-audit): `0` float literals, `0` `float()` calls, `0` forbidden imports, `0` raw `int / int` divisions, `0` `assert` statements.
- Exact `8x8` `Z[i]` Pauli check `D^2 = 6D`: PASS.
- Gap-free adaptive rational interval certification covering all of `[-1, 1/3]`: `30,751` leaves (`R1a`: `10,560`, `R1b`: `15,913`, `R2`: `4,272`, `R3`: `6`), minimum certified margin `>= 71e-12 > 0`.
- Planted-error negative controls: `8/8` rejected (`NC1_weight_sum_mismatch`, `NC2_negative_weight`, `NC3_pythagorean_fail`, `NC4_degenerate_bin`, `NC5_bin_exceeds_half`, `NC6_corrupt_pauli_D2_6D`, `NC7_overtight_target_0.626`, `NC8_kappa_gt_1`).

## SHA-256

```text
ecf1245c684a31c0b13040a4e4eade609e4e961e4033acb9f5bafe373860b4e6  cert_c50a_v2.json
10c004533f15075356deee461994a7576c0d076cabea47aa2e28a7836e9643e4  verify_c50a_v2.py
```
