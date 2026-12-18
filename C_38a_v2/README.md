# C_38a_v2: Square-Lattice SAW Connective Constant Lower Bound

Certified rigorous lower bound on the square-lattice self-avoiding walk connective constant $C_{38} = \mu_{\mathbb{Z}^2}$:

$$\mu_{\mathbb{Z}^2} > \frac{2^{64}}{7005132100000000000} = 2.633318517106843\ldots > \frac{5266637}{2000000} = 2.6333185$$

## Comparison Against Prior Records

| Entry | Certified Lower Bound | Improvement vs Live `[Tir2026-38a]` | Improvement vs Open PR #1040 |
| ----- | --------------------- | ----------------------------------- | ---------------------------- |
| `[Son2026-38a]` | $2.6333^*$ ($2^{64}/7005181359400581633$) | $-7.75 \times 10^{-6}$ | $-8.23 \times 10^{-6}$ |
| `[NW2026-38a]` | $2.6333075^*$ ($2^{64}/7005161407738956280$) | $-2.51 \times 10^{-7}$ | $-7.27 \times 10^{-7}$ |
| `[Tir2026-38a]` (live) | $2.63330775^*$ ($2^{64}/7005160740000000000$) | baseline | $-4.76 \times 10^{-7}$ |
| `d3lefts` PR #1040 (open) | $2.633308226535349^*$ | $+4.76 \times 10^{-7}$ | baseline |
| **`C_38a_v2` (this bundle)** | **$2.6333185^*$ ($2^{64}/7005132100000000000 = 2.6333185171\ldots$)** | **$+1.077 \times 10^{-5}$** | **$+1.029 \times 10^{-5}$ ($21.6\times$ PR #1040's step)** |

## Method Summary

1. **Fresh Exact Outward-Rounded Transfer-Matrix Tables (`fresh_v2.json.gz`)**:
   At $q_{\text{fresh}} = 7005132500000000000$ ($2^{64}/q_{\text{fresh}} = 2.6333183667\ldots$), using Sonny's zero-float `__uint128_t` C++17 transfer-matrix engines (`strip_bc_exact.cpp` and `kernel_a_stream.cpp` from pinned commit `01008c85`), we recomputed:
   - Exact outward-rounded strip tables $I_w^{\mathrm{lo}}, F_w^{\mathrm{lo}}, F_w^{\mathrm{hi}}$ for all widths $w = 1, \dots, 17$ (and $B_1^{\mathrm{hi}}$),
   - Exact leading seam vectors $V_w^{\mathrm{lo}}$ for $w = 4, \dots, 16$,
   - Exact 3-to-3 seam kernel images $(K_d U)^{\mathrm{lo}}$ for $d = 1, \dots, 12$.
2. **Exact 96-Bit Outward-Downward Directed-Power Length Transport**:
   Only the remaining high-order tail ($I_{18..19}^{\mathrm{lo}}$, $F_{18}^{\mathrm{lo}}$, $V_{17..18}^{\mathrm{lo}}$, $(K_{13..14} U)^{\mathrm{lo}}$) is transported from the pinned `[Son2026-38a]` base tables (`base.json.gz`, $q_0 = 7005181359400581633$) to $q_{\text{new}} = 7005132100000000000$ under the audited degree caps `strip_cap(w, g) = 80*w^2 + (241+g)*w + 8` and `kernel_cap(d) = 120*d^2 + (496+8*64)*d + 12`, and `fresh_v2.json.gz` is transported from $q_{\text{fresh}}$ to $q_{\text{new}}$ ($0 < q_{\text{new}} < q_{\text{fresh}} < q_0$). Upper bounds $B_1^{\mathrm{hi}}$ and $F_w^{\mathrm{hi}}$ ($w = 1..17$) at $q_{\text{fresh}}$ remain rigorous upper bounds at $q_{\text{new}} \le q_{\text{fresh}}$ by non-negativity of SAW generating-function coefficients.
3. **Exact $h = 1$ Non-Seam End-and-Middle Refilling on $V_{18}$**:
   Applies the exact disjoint $h = 1$ non-seam refilling extension of `[Gu2026]` / `[Son2026-38a]` with $\lambda_1 = 81/500$ at finite stage $k = 400$ using $w_{\text{stage}}[i] = \lfloor (1 - r^k) f U[i] / S \rfloor$, adding $+5856964061709 / 2^{56} \approx +0.000081281704$ to the normalized renewal mass.

## Exact Certificate Numbers ($S = 2^{56} = 72057594037927936$)

- $q_{\text{new}} = 7005132100000000000$
- $q_{\text{fresh}} = 7005132500000000000$, $q_0 = 7005181359400581633$
- Headline rational: $5266637 / 2000000 = 2.6333185$ ($2000000 \cdot 2^{64} - 5266637 \cdot q_{\text{new}} > 0$)
- Subsolution scaling factor: $f = 66160373471135953$
- Minimum subsolution slack across all $4{,}096/4{,}096$ states: $579106808314 > 0$
- Contraction witness: $r = 944/1000$, finite stage $k = 400$
- $m_{\mathrm{lo}} = 71510026282235750$, $z_{\mathrm{lo}} = 590345450285918$
- $h = 1$ non-seam refilling ($\lambda_1 = 81/500$): $\mathrm{ext}_{\mathrm{lo}} = 5856964061709$ ($+0.000081281704$)
- Pure finite-stage mass: $\ge 0.999923167030949$
- Combined finite-stage mass: $\ge 1.000004448735396 > 1$

## Verification

```bash
python3 -W error verify_c38a_v2.py
```

Verified result:
- Exit code `0` under `python3 -W error` in `0.76s` (`64.9 MB` peak RSS)
- Self-AST-audit: `0` asserts, `0` float literals, `0` `float()` calls, `0` true-division operators, `0` banned imports
- Analytic $w = 1$ cross-check: `4097/4097` exact integer checks PASS
- Planted-error negative controls: `8/8` REJECTED

## File Inventory and SHA-256 Digests

| File | SHA-256 |
| ---- | ------- |
| `c38a_v2_cert.json` | `eaf0337730115e07ed3422ddf9ccfeb682ec7670ea989ce68ced5b5673e8c2ad` |
| `verify_c38a_v2.py` | `a5276b5b8083bdda7d8cf2aaa4adaf4ea2209ba9bfc8e8469aedc8ac248eda14` |
| `base.json.gz` | `e54988dfa68c5e0d9740a073af1a326ba2e6f27118e79d7eb9ea48491c934590` |
| `fresh_v2.json.gz` | `8b0d60b664e779a6a1b818a0aa5bd511977fdf6cc48748bd98e32b9ed90e698e` |
| `build_fresh_v2.py` | `6cfc2ba4236f456c8fef1c6ebedc97671fc3ee0c6b74c57838e811cb0adeee68` |
