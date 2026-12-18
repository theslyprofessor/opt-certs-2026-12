# C_18a (v2): Polynomial Freiman-Ruzsa (Marton's Conjecture) Covering Exponent Upper Bound

## Certified Record

- **Constant:** $C_{18}$ (`18a`, upper bound on the Polynomial Freiman-Ruzsa / Marton covering exponent over $\mathbb{F}_2^n$).
- **Certified Upper Bound:**
  $$c_{\mathrm{KL}} \le \frac{398{,}396{,}287}{100{,}000{,}000} = 3.983962870, \qquad C_{18} = 1 + c_{\mathrm{KL}} \le \frac{498{,}396{,}287}{100{,}000{,}000} = 4.983962870.$$
  The exact unrounded certificate fraction is $C_{18} = 4.983962869727\ldots < 498396287/100000000$ (first sub-`4.984` certified upper bound).
- **Strict Improvements:**
  - **vs. live record (`[Iqb2026h]`, `4.986800651`):** `-0.002837781` (`-2.837781e-3`).
  - **vs. open PR #1100 (`4.985891926`):** `-0.001929056` (`-1.929056e-3`, more than `2.1x` the entire gain of PR #1100 over `[Iqb2026h]`).
  - **vs. PR #1062 (`4.986140568960`):** `-0.002177698960`.
  - **vs. `[U2026]` (`4.998086352`):** `-0.014123482` (`8.38x` deeper below `5` than `[U2026]`).

## Method

1. **100% Native `[U2026]` / `[Iqb2026h]` Row Semantics:**
   All `495` identities (`235 klbranch` in `inner` mode at `kl_trial = 498/125 = 3.984` + `260 klstep` in `kl` mode descending monotonically from elementary initialization `b_0 = 16`) use exclusively native `r5_cert.py` / `Diagram` row tags: zero `general` rows, zero uniform-only `klplus` rows, zero infinitesimal `tmix` limits, and zero common bootstrap.
2. **Densified Cyclic Envelope (`kl_curve`), Lower `kl_trial = 498/125`, and Finer `inner` Mixing Weights:**
   In `[Iqb2026h]` and PR #1100, `kl_curve` had `112` rays with large slope gaps (up to `1.39x` around the most active `cyc` tangents) and was frozen at `kl_trial = 1993/500 = 3.986`. We densified the interior slope grid of `kl_curve` (`112 -> 245` rays), expanded `inner`-mode `mix` weights and `cyc`/`ucyc`/`anycyc`/`pcyc`/`rotate` tangent indices, lowered `kl_trial` from `3.986` to `498/125 = 3.984`, converged the cyclic envelope via fixed-point iteration, and pruned to the `235` transitively reachable active rays (`max klbranch ratio = 0.999997858696 < 1`).
3. **Exact `QQ` Basis Extraction & Monotone Universal KL Descent:**
   Every `klbranch0..234` and `klstep0..259` identity is solved exactly over $\mathbb{Q}$ via sparse Markowitz Gaussian elimination and encoded with strictly positive decimal integer multipliers (`173,948` total multipliers across `495` identities) and a positive integer denominator, checked to exact zero coordinate residual in `fractions.Fraction`.

## Files & SHA-256 Checksums

- `c18a_v2_cert.json.gz` (`63M`): Exact rational certificate (`495` identities, `173,948` strictly positive exact integer multipliers).
  - SHA-256: `7f8f227a4a98912aebd9c8aaeb9e21fe011a6bd1ffc19779b7a809a23167f0fa`
- `verify_c18a_v2.py` (`46K`): Standalone pure-stdlib zero-float, zero-assert Python 3 verifier (`0` AST float literals/calls, `0` AST asserts, `14/14` adversarial negative controls).
  - SHA-256: `d1255ec1d37539d335607a04b23c4ce32209e3d16b677174b5ed22c37b938c83`

## Verification

```sh
python3 -W error verify_c18a_v2.py
```

Verified output:
- Exit code `0`, zero warnings, `0` AST float literals/calls, `0` AST asserts.
- Runtime: `11.565s` full certificate verification + `14/14` adversarial negative controls rejected cleanly.
