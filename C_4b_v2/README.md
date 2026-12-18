# C_4b v2: Furstenberg-Sarkozy Lower Bound Record

Certified all-scale lower bound:

$$C_{4b} \ge \frac{758076588229}{10^{12}} = 0.758076588229$$

## Comparison vs Prior Records

| Reference | Exact Rational Lower Bound | Decimal | Delta vs Prior |
| --- | --- | --- | --- |
| [Chen2026] | `37903823277 / 50000000000` | `0.75807646554` | baseline |
| [Tir2026-4b] | `303230586217 / 400000000000` | `0.7580764655425` | `+2.500e-12` |
| **C_4b v2 (this bundle)** | **`758076588229 / 1000000000000`** | **`0.758076588229`** | **`+1.226865e-7` over [Tir2026-4b] (`+1.226890e-7` over [Chen2026])** |

## Method Summary

Within the nine-component interval-moment CRT framework of [Nas2026b] and [Chen2026] on $S_0 = \{2, 3, 5, 7, 11, 19, 23, 31, 43, 59, 103\}$:

1. **Globally optimized $(19, 23)$ base schedule (`q437_base_opt.txt`)**: Starting from [Chen2026]'s 3-word-swapped $3{,}645$-word $(19, 23)$ depth-$(3,2)$ DAG (transitive reduction: `5,985` cover edges), primal coordinate ascent on the interval endpoints $[a_i, b_i]$ raises the base moment $M_1$ from `2430.866922` (`M_1^2 = 5,909,113.99`) to `2431.053324` (`M_1^2 = 5,910,020.26`, a `+906.3` jump before doubling).
2. **Doubled $(19, 23)$ depth-$(6,4)$ retiming & exact `__int128` certification (`certify_q437_doubled.cpp`)**: Over all $3{,}645^2 = 13{,}286{,}025$ words, 30 interleaved rounds of $2^{22}$-cell (`4,194,304`-cell) piecewise-linear monotone retiming and forward+backward midpoint slack widening (`tight_ends` + `tight_starts`), followed by exact `__int128` integer quantization (`scale = 10^18`), 2 exact `__int128` widening passes, and independent forward/backward longest-path verification (`span_f == span_b == 999999999998391830`, `min_w = 69584397779 > 0`, `max_w = 5695662141564464`). Raises the doubled $(19, 23)$ moment from [Chen2026]'s `5,910,629.965212` to `5,910,923.461923` (`+4.965451e-5` in log moment), certified into an exact 12-bit relative dyadic concavity-chord histogram (`chords_437_v2.txt.gz`, `44,941` bins, `13,286,025` vertices).
3. **Exact rational 9-component budget certification (`c4b_v2_cert.json`)**:
   - Denominator: `10^13`
   - Budgets (`10^13 * f_m`):
     - `3`: `1819165706854`
     - `7`: `857669125884`
     - `11`: `1072016906500`
     - `31`: `891339950240`
     - `59`: `421398315364`
     - `103`: `23625650230`
     - `5,43`: `264948012566`
     - `19,23`: `681370310621`
     - `binary`: `1549231904928`
   - Strict budget surplus: $\sum_{m=1}^9 f_m - \alpha = \frac{897}{10^{13}} = +8.97 \times 10^{-11} > 0$.

## Verification

Run the standalone pure-stdlib AST-zero-float, zero-assert Python 3 verifier:

```bash
python3 -W error verify_c4b_v2.py
```

Verified metrics:
- Exit code: `0` under `python3 -W error`
- Runtime: `5.15s`, peak RSS: `95.5 MB`
- AST audit: `0` float literals, `0` `float()` calls, `0` `assert` statements, `0` `math`/`numpy`/`scipy`/`decimal` imports
- Planted-error negative controls: `6/6` rejected

To independently reproduce `chords_437_v2.txt.gz` from `q437_base_opt.txt`:

```bash
clang++ -O3 -std=c++20 certify_q437_doubled.cpp -o certify_q437_doubled
./certify_q437_doubled q437_base_opt.txt chords_437_v2.txt
gzip -9 -n -f chords_437_v2.txt
```

## SHA-256 Checksums

| File | SHA-256 |
| --- | --- |
| `verify_c4b_v2.py` | `d0620f86f01bdce5b93c63baf19d6d68cbbb5e0e0de27b22e3b246fd5e98d0c2` |
| `c4b_v2_cert.json` | `709ffac4feafc304421aaba0abc20b9c0a77f2c83fc6fa770302bfe6d4cd2660` |
| `chords_437_v2.txt.gz` | `62d81afcca9618187ea31b3e23c0f9e88c0f3d761dcca546a51be930f96816a7` |
| `certify_q437_doubled.cpp` | `43340dc95cdcc7bc9b7bde9ff4d2ca9f8c125c8851e96803df044474b2ec8268` |
| `q437_base_opt.txt` | `96c0fba19c2a8ddbb7ec1f927d2849bd400092acef815f4783aa675fe08817a0` |
| `naslund-5a83f417.tex` | `4472c9a90c6282fb39e6768929c5a0a6ff28c4ec1f8289c89b4f1e16306881c6` |
| `retimed_joint_prime_grid.txt` | `37cdae528cd6c720826979727620462c1df364c40a82181d3e581c5a137f95f1` |
| `binary-return-final.json` | `f5acb83523ae0fd0e5a91513844586038f2784ec692c51f9918a45730a21a7ca` |
