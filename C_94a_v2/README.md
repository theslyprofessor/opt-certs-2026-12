# C_94a v2: Online Bin Packing Asymptotic Competitive Ratio Upper Bound

Exact rational certificate establishing

$$C_{94a} \le \frac{7845880587}{5000000000} = \frac{15691761174}{10^{10}} = 1.5691761174$$

with finite guarantee

$$A(I) \le \frac{15691761174}{10^{10}} \cdot \mathrm{OPT}(I) + 7919$$

for every finite real input $I \subset (0, 1]$, under the [WU2026-94a-v6] temporal Advanced Harmonic reduction.

## Comparison Against Prior Bounds

| Bound | Exact Rational | Delta vs This Certificate | Reference |
| --- | --- | --- | --- |
| `1.569206000001*` | `1569206000001 / 10^12` | `-0.000029882601` (`-2.988e-5`) | [WU2026-94a-v6] |
| `1.56920580001*` | `156920580001 / 10^11` | `-0.000029682610` (`-2.968e-5`) | [NW2026-94a] |
| `1.5691906494*` | `7845953247 / 5000000000` | `-0.000014532000` (`-1.453e-5`) | [Tir2026-94a] (live merged) |
| `1.56919050005*` | `156919050005 / 10^11` | `-0.000014382650` (`-1.438e-5`) | d3lefts open PR #1038 |
| **`1.5691761174*`** | **`7845880587 / 5000000000`** | **0 (new record)** | **This certificate (C_94a v2)** |

## Structural Compatibility with [WU2026-94a-v6]

- Byte-identical to [WU2026-94a-v6]: `bounds` (984 size bounds, tiny cutoff `1/240`), `bands` (15 tiny bands), `reserves`, `closure` (`hybrid-uniform`), `global-anchors` (`width-scaled`), `tiny-weights`, all 4,059 proportion support keys, all 3,000 dual interval endpoints `(x, y)`, active row range `1342..2097` (756 rows), matching rule, anchor rule, and all 10 time-charge laws (`LAWS`).
- Modified via 35 adaptive trust-region SLP rounds (`search/descend_v2.py`) starting from [Tir2026-94a]:
  - `proportions`: 2,871 rational shares revised across 498 classes (exact probability simplices preserved).
  - `duals`: 545 dual rows revised (all large-class dual inequalities and active-row `w >= 3/5`, `w + MAX_EPS + v - u <= 1` guards preserved).
- Exact tiny mean-fill lower bound: `B = 42016800000000005017699 / 65931759021966671153040` (`~0.637277097 >= 1/2`).
- Base allowance: `8779`, finite additive allowance: `<= 7919` bins (unchanged from [WU2026-94a-v6]).
- Tightness: `15691761174 / 10^10` passes all 3,000 intervals (whole-bin + gap); `15691761173 / 10^10` fails on rows `2909, 2910, 2911` (independent cross-check via WU `exact.py` gives row 2909 gap = `1.569176117310`).

## Verification

Run the standalone pure-Python 3 stdlib zero-float verifier:

```bash
python3 -W error verify_c94a_v2.py
```

Expected output (~15s):

```text
AST_AUDIT: PASS (zero float, zero math)
GUARDS: PASS (3000 contiguous rows, 756 active, tiny B=42016800000000005017699/65931759021966671153040 >= 1/2, additive <= 7919)
PRICING: PASS (3000/3000 whole + gap exact upper-bound certified <= 7845880587/5000000000)
NEGATIVE_CONTROLS: 7/7 rejected
ELAPSED_MS: 14743
```

No fresh Lean build or third-party replay is claimed.

## SHA-256 Checksums

```text
31f4e65d733d4a798e337c2becdb4d769fd2e3ae4057ae4c7f03ad659782fa90  verify_c94a_v2.py
f31ccf16b248a5059b0c395b99bc9b0f0046afa4225e41264b4da3bc54207b0f  certificate/bands
b24a3b9b653915451b4fc49e07ed6d77ba82d17e035084e8a4821423219d7458  certificate/bounds
72e11d7f65f63cc6bd3e8addb5b360c1d782ecc707220f3131567f1729e11126  certificate/closure
ebafd2bae972521612deca88a11c110e94220281058c5f5b686d7443feb8b2d8  certificate/duals
a021095c0e48be44b0f8949a24cd5964d4125f8b8d7a0591ec3d8fe8d789f13b  certificate/global-anchors
a71635e86301185e4f52375d5495ef4d64835c6d238f59831cd90c4991923683  certificate/proportions
6f5057c24219756a0eb790aabf558ca910e7b9bc5c3afa2148c6d4a76828914b  certificate/reserves
8853d0640ee4b20a3d4c8c45e73bab77e924d73e500334c5f00864904782f2e7  certificate/tiny-weights
3f50eaf295629a4e41c91951c5151ea8a01690a685fa1a5f89024bd67e50d51c  search/descend_v2.py
```
