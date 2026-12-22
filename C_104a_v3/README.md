# Constant 104a (1/3-2/3 Conjecture) v3 Exact Rational Certificate

Standalone pure-Python 3 standard-library zero-float, zero-assert verifier proving the strict lower bound on the balance constant of finite posets (`teorth/optimizationproblems` constant `104a`):

$$C_{104} > \frac{30729}{100000} = 0.30729$$

strictly improving the live record `3841/12500 = 0.30728` (`[Tir2026-104a-v2]`) by `+1/100000 = +0.00001` (and `[Gu2026]`'s `6141/20000 = 0.30705` by `+3/12500 = +0.00024`), built strictly on the exact same 7 literature inputs (`OneThird.Inputs`: Kahn-Saks `[KS84]` + 6 linear-extension inequalities of Bai-Chan `[BC26]`).

## Key Refinement over v2

- Finer 13-subinterval, 23-branch `(h, a)` re-partitioning of `h in [0.208, 0.290]` in the `|T| = 2` Step 12-14 coupling (splitting `[0.208, 0.222]` at `0.215` with a 2-branch `a`-split on `[0.215, 0.222]`, and splitting the `P2`/`P1` crossover `[0.2325, 0.237]` into `[0.2325, 0.2330, 0.2335, 0.2345, 0.2370]` with branch-specific `P1`/`P2`, `ks`, `f_line`, `g0`, `tau_neg`, `B0_tau`, and `B0_zero`), retaining global displacement `M < 359/500 = 0.718`.

## Verification

```bash
python3 -W error verify_104a_v3.py
```

- Pure Python 3 stdlib (`fractions.Fraction`, `int`, `ast`, `time`, `pathlib`).
- AST audit: `0` float literals, `0` `float()` calls, `0` forbidden imports, `0` `assert` statements.
- All sections verified (`Sec 3`, `4-Global`, `4-Local`, `5`, `6-T2`, `6-l5`, `7`), `9/9` planted-error negative controls rejected.
- Runtime: `~3.26s`, peak RSS `~41 MB`.

## SHA-256

```text
39fb5559ac00a8bde3bbdec3ff34ae35480b8bf0c92a352aa93778dd64b9243d  verify_104a_v3.py
```
