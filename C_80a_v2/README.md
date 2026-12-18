# Ising Perceptron Capacity Threshold C_80a: 100-Digit Two-Sided Gardner Root Bracket

Pure Python 3 standard-library zero-float certificate establishing the 100-digit
two-sided Gardner root bracket (width `10^-100`):

```
alpha_lb = 8330785997395792336890868932669659080521327502626644995121153545894613629680905334138135980275498722 / 10^100
         = 0.8330785997395792336890868932669659080521327502626644995121153545894613629680905334138135980275498722

alpha_ub = 8330785997395792336890868932669659080521327502626644995121153545894613629680905334138135980275498723 / 10^100
         = 0.8330785997395792336890868932669659080521327502626644995121153545894613629680905334138135980275498723
```

with `alpha_lb < alpha* < alpha_ub`. Identifying `alpha*` with the Ising perceptron
capacity `C_80` relies on `[DS2025]` Proposition 1.3 and `[Shm2026]` Theorem 1.1.

## Comparison vs Prior Records

| Source | Bracket Width | Precision | Improvement |
| ------ | ------------- | --------- | ----------- |
| `[Du2026-80a]` (Lean 4) | `10^-21` | 21 digits | 79 orders of magnitude tighter |
| `[Tir2026-80a]` (live) | `10^-26` | 26 digits | 74 orders of magnitude tighter (`+3.267e-27` LB, `-6.733e-27` UB) |
| PR #1065 (`d3lefts`, open) | `10^-60` | 60 digits | 40 orders of magnitude tighter |
| **This record (`C_80a_v2`)** | **`10^-100`** | **100 digits** | **New record on both sides** |

## Certified Fixed-Point Brackets and Free-Entropy Signs

- **Lower endpoint** `alpha_lb`:
  - `q_lo_L = 0.56394908008456163626046971856729569418844399367478563950864742519869855852037301684125516649785181680452`
  - `q_hi_L = 0.56394908008456163626046971856729569418844399367478563950864742519869855852037301684125516649785181680455`
  - `F(alpha_lb, q_lo_L) >= +3.726756e-105 > 0`, `F(alpha_lb, q_hi_L) <= -3.967518e-105 < 0`
  - `G_ising(alpha_lb, q, psi) in [+4.462907e-101, +4.485379e-101] > 0` across the entire fixed-point box
- **Upper endpoint** `alpha_ub`:
  - `q_lo_H = 0.56394908008456163626046971856729569418844399367478563950864742519869855852037301684125516649785181688407`
  - `q_hi_H = 0.56394908008456163626046971856729569418844399367478563950864742519869855852037301684125516649785181688410`
  - `F(alpha_ub, q_lo_H) >= +4.076927e-105 > 0`, `F(alpha_ub, q_hi_H) <= -3.617347e-105 < 0`
  - `G_ising(alpha_ub, q, psi) in [-6.404872e-101, -6.382401e-101] < 0` across the entire fixed-point box

## Mathematical Method

1. **576-bit outward-rounded integer balls + 128-bit remainder intervals**:
   Pure stdlib `int` and `fractions.Fraction` only. Zero floating-point literals,
   zero float-producing calls (`ast-zero-float-check.py`: `0` violations), `0` asserts.
2. **Underflow-free Gaussian tail `Psi(x)` and Mills ratio `M(x) = Psi(x)/phi(x)`**:
   Backward Taylor-jet table on `[0, 20]` (order 76, `h = 1/8`, self-checking
   `1/2 in Psi(0)` to `6.3e-123`) paired with the exact alternating asymptotic
   bracket for `M(x)` at `x >= 18`.
3. **Analytic Mills-integral derivative majorant for `z >= 2`**:
   From `M(x) = int_0^infty exp(-xt - t^2/2) dt`, every derivative satisfies
   `|M^(k)(x)/k!| <= 1/x^(k+1)`, yielding by Leibniz's rule on `M*E = 1` the
   closed-form majorant `|E^(k)(sz)/(k! dz^k)| <= E_max * c * (c+1)^(k-1) / z^k`
   for `z >= 2`, completely eliminating Riccati interval wrapping at large `z`.
4. **Rigorous Mean-Value Theorem (MVT) enclosure**:
   Evaluates the full 111-120 digit integrals once at `(s_0, psi_0)` and bounds
   all 4 endpoints and both full fixed-point boxes over the parameter envelope
   using exact Gaussian integration-by-parts identities
   `I_G3'(s) = -(s/(1+s^2)) I_R(s)` and `I_G1'(psi) = (1 - I_P(psi))/2`
   together with rigorous interval enclosures of `I_R'(s)` and `I_P'(psi)`.

## Verification & Integrity

```bash
python3 -W error verify_c80a_v2.py
```

- Runtime: `~9.5s` on Apple Silicon (`Python 3.12`)
- AST zero-float audit: `0` violations
- Assert count: `0`
- Planted-error negative controls: `6/6` rejected
- Independent cross-check (`mpmath` 115 dps): `G(alpha_lb) = +4.474143286e-101`, `G(alpha_ub) = -6.393636912e-101` (both strictly inside our certified boxes)
- SHA-256 (`verify_c80a_v2.py`): `8d7ae5a3829aa6e4db479e474e283967626dcb5196df3a1e79a3aa9ec2bd4759`
