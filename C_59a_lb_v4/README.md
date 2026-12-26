# Lower Bound Certificate for C_59a (Bidisc Bohr Radius K_2, Degree 26)

## Theorem

Let $D^2 = \{z = (z_1, z_2) \in \mathbb{C}^2 : |z_1|, |z_2| < 1\}$ be the unit bidisc, and let $S_2$ be the Schur class of holomorphic functions $f : D^2 \to D$. The bidisc Bohr radius $K_2$ satisfies:

$$
K_2 \ge \frac{302825279490896}{10^{15}} = \frac{18926579968181}{62500000000000} = 0.302825279490896.
$$

This improves the previous degree-20 lower bound `[Tir2026-59a-v2]` (`0.302825279371*`) by $+1.19896 \times 10^{-10}$, narrowing the gap to the 100-digit upper bound `[Tir2026-59a-v3]` (`0.3028252794909875948...*`) from $1.1999 \times 10^{-10}$ to $9.159 \times 10^{-14}$ (closing `99.9237%` of the remaining gap, a `1,310x` reduction).

## Certificate Summary

- **Formulation:** Swap-symmetric sparse Agler-Herglotz SDP / matrix-cube certificate at total degree `K = 26` (`N = 378` monomials: `1` Main `378 x 378` LMI + `375` sparse cube blocks = `376` strictly positive definite blocks).
- **Base radius:** `r_0 = 946328998409 / 3125000000000 = 0.30282527949088`.
- **Quantization:** Exact integers over `2^64` (`sbits = 64`), exact dyadic weight majorization over `2^84` (`wbits = 84`).
- **Truncation bound:** `B = 4503599627369433 / 2^52 = 0.9999999999997639...`.
- **Newman tail:** `T_27(r_0) <= 1.475637e-13`, leaving exact base slack `+8.846966e-14 > 0`.
- **Kirschenman rescaling:** `s = 302825279490896 / 10^15`, leaving exact rational slack `+2.403322e-15 > 0`.
- **PD certification:** Exact integer Gram-residual Cholesky + Gershgorin strict diagonal dominance (minimum relative DD margin `0.9535` across all `375` cube blocks, `0.9932` on the `378 x 378` Main LMI).

## Verification

Run the standalone zero-float, zero-assert, pure-Python 3 stdlib streaming verifier:

```bash
python3 -W error verify_59a.py
```

- Certificate verification: `8.06 s`; total with `15/15` planted-error negative controls rejected: `17.92 s`.
- Memory: `41.23 MB` max RSS (`43,237,376` bytes).
- Format: `certificate.json.gz` (`5.5 MB`) is valid RFC 8259 JSON formatted one cube block per line so both streaming verifiers and standard `json.load()` replayers work without modification.

## Files and Checksums

| File | Size | SHA-256 |
| --- | --- | --- |
| `verify_59a.py` | 22 KB | `34c66af6f037dd003eb0b54f17e1d36e61b1cfc178b68e3fb22b0df17366f2e0` |
| `certificate.json.gz` | 5.5 MB | `9b09bb3e252237f991a5de3dc8c3b847cf429d7357c7dabe6cfdb8850f8afe50` |
