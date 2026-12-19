# Certified Lower Bound Improvements for $C_{3b}$ and $C_{3c}$

This directory contains standalone, zero-float, AST-audited exact rational lower-bound certificates strictly improving the live world records on **both** Kakeya-type sum-difference constants $C_{3b}$ and $C_{3c}$ (each strictly exceeding `[See2026-3bc]`'s exact witnesses and support suprema).

---

## 1. Constant $C_{3b} = SD(\{0, 1, \infty\}; -1)$ (21-Point Exact Law)

- **Support**: 21-point symmetric difference-injective set
  $$E_{21} = \{(x, y) \in \{-5, \dots, 5\}^2 : x + y \in \{0, 1\}\} \subset \mathbb{Z}^2,$$
  extending `[See2026-3bc]`'s 19-point support ($|x-y| \le 9$) by the symmetric tail pair $(5, -5)$ and $(-5, 5)$ ($d = \pm 10$).
- **Common denominator**: $D = 10^{600}$, strictly positive integer weights (minimum weight $174836214215364106713978003086321820$, 36 digits), exact $(x, y) \leftrightarrow (y, x)$ symmetry, strict $x - y$ injectivity onto $[-10, 10]$, exact integer marginal-entropy rebalancing ($H(X) = H(Y) \approx H(X+Y)$).
- **Certified 355-decimal-digit lower bound** (outward-rounded $2^{-2100}$ dyadic rational $\operatorname{atanh}$ enclosure):
  $$C_{3b} > 1.7789888414206935498051938874772894751100085774683103512618163097637413010956251806586439824934702447768752707713334117817725712753076366265098152806610836585089843783464952539457960698541979926963259305720567368471162036187718409610618512645357688971697365602346798888639749861240875481063584045344115885441294402932290092532229162773551828548496747606970$$
- **Strict gain over live `[See2026-3bc]`** (19-point witness at scale $10^{340}$):
  `+1.236106e-340` (first differing digit at decimal place 340; also strictly exceeds the exact real-number 19-point supremum).

### Verification (`verify_c3b_21pt.py`)
```bash
python3 -W error verify_c3b_21pt.py
```
- Runtime: ~0.46 s
- Self-AST audit: `0` float literals, `0` `float` references, `0` true-division `/` operators, `0` `assert` statements, `0` banned imports
- Negative controls: `9/9` strictly rejected (`corrupt_sum`, `zero_weight`, `negative_weight`, `bool_as_int`, `duplicate_point`, `break_symmetry`, `break_diff_injectivity`, `inflated_claim`, `corrupt_sha256`)

---

## 2. Constant $C_{3c} = SD(\{0, 1, 2, \infty\}; -1)$ (111x109 Two-Law Exact Certificate)

- **Support**: Two-law centrally symmetric difference-injective carry-free base-256 construction on $\mathbb{Z}^2$ at exact common integer scale $D = 10^{200}$ (both atom-weight sums and the multiplicity sum equal $10^{200}$ exactly), extending `[See2026-3bc]`'s `81x79` support (and `101x99`) to **`111x109`** by adding 5 KKT-optimal symmetric pairs in Law 0 (`(24,-26), (26,-26), (28,-25), (26,-28), (26,-29)`) and 5 in Law 1 (`(22,-28), (30,-21), (26,-26), (28,-26), (32,-26)`).
- **Carry-free & injectivity**: Both laws are strictly centrally symmetric, strictly $x - y$ injective, and satisfy $\max(|x|, |y|, |x+y|, |x+2y|, |x-y|) = 58 < 128$ (strictly carry-free in base 256).
- **Certified 115-decimal-digit lower bound** (outward-rounded $2^{-460}$ dyadic rational $\operatorname{atanh}$ enclosure):
  $$C_{3c} > 1.6748942113071162302168908054267773235060034167319031603696848749638563060550941141778465233565701839213552245360051$$
- **Strict gain over live `[See2026-3bc]`** (`81x79` witness at scale $10^{170}$):
  `+4.343640e-79` (first differing digit at decimal place 78; also strictly exceeds the `101x99` witness by `+7.777389e-109`).

### Verification (`verify_c3c_111x109.py`)
```bash
python3 -W error verify_c3c_111x109.py
```
- Runtime: ~0.11 s
- Self-AST audit: `0` float literals, `0` `float` references, `0` true-division `/` operators, `0` `assert` statements, `0` banned imports
- Negative controls: `8/8` strictly rejected (`inflated_claim`, `break_central_symmetry`, `duplicate_diff`, `break_carry_free`, `zero_weight`, `corrupt_sum`, `bool_as_int`, `corrupt_sha256`)

---

## Artifacts & SHA-256 Checksums

| File | SHA-256 |
| --- | --- |
| `witness_21pt.json` | `25c4bc5448a77f732dd49cc4bd6413c907c02238107a17ce6c27652f9b7fce67` |
| `verify_c3b_21pt.py` | `61a1a972803b6b52ddb874f888b1f21de6b4cc78d78ad905b528f1ba0f03a5f7` |
| `witness_z_111x109.json` | `cdcbbade6d0912a21e8983c5024f6b12d5a0a1cae958dbbd4c09a2cce9fd3e18` |
| `verify_c3c_111x109.py` | `17c96e8d366565cc4a414d717fb8176c022bcd09b39ef6499e6e1d8a617afdb9` |
