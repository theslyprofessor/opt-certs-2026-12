# Reciprocal Fourier Extremal Constant at A = 4 (`C_97a >= 10^11 / 117501754853`)

Standalone pure-Python 3 standard-library zero-float certificate and verifier proving the unconditional dual Fourier uncertainty bound

$$\mathcal{C}^{+}(4) \le \frac{117501754853}{10^{11}} = 1.17501754853$$

and hence for the reciprocal constant $C_{97a} = 1 / \mathcal{C}^{+}(4)$ (`teorth/optimizationproblems` constant `97a`):

$$C_{97a} \ge \frac{100000000000}{117501754853} = 0.8510511194075740\ldots$$

## Comparison to Prior Bounds

| Reference | Lower bound on $C_{97a}$ | Upper bound on $\mathcal{C}^{+}(4)$ | Improvement of v3 on $C_{97a}$ |
| --- | --- | --- | --- |
| Live merged `[Tir2026-97a-v2]` | $12500000000/14687719357 = 0.8510511193858454\ldots$ | $1.17501754856$ | $+2.1729 \times 10^{-11}$ ($\Delta \mathcal{C}^{+} = -3.0 \times 10^{-11}$) |
| **This certificate (`C_97a_v3`)** | **$10^{11}/117501754853 = 0.8510511194075740\ldots$** | **$1.17501754853$** | **Closes 8.1% of remaining `[Tir2026-97a-v2]` to `[Abd2026c]` gap** |
| Primal upper bound `[Abd2026c]` | $< 0.8510511196544389855\ldots$ | $> 1.1750175481891619577\ldots$ | Remaining gap: $2.4686 \times 10^{-10}$ |

## Mathematical Construction

Extends `[Tir2026-97a-v2]` ($T = 32$, $2{,}622$ piecewise-linear segments with $99$ exact jump discontinuities) from $K = 20$ to $K = 28$ rational sine-tail terms $\psi(t) = \sum_{k=1}^{28} a_k \sin(2\pi y_k t)/(\pi t)$ for $|t| > 32$ aligned to the zeros of the `[Abd2026c]` primal witness $G^*$, jointly re-optimized via trust-region cutting-plane LP with parabolic continuous peak refinement.

## Checksums (SHA-256)

```
ce8fe754dc52247e009eabba78cc33fcf25bda4cf6f97c726311a70e3e4ea970  certificate_c97a_v3.json
9a58d1fe99ae8d66c0aab3a67ef4452a1e3218bef9ae3c62b47bdf9ef14dfbb2  verify_c97a_v3.py
```

## Verification

```sh
python3 -W error -O -I verify_c97a_v3.py certificate_c97a_v3.json --all
```

Verified on ARM64 macOS:
- Self-AST zero-float / zero-math / zero-Div / zero-Assert gate: PASS
- Exact admissibility on $[-1, 1]$, $[1, 32]$, and $(32, \infty)$: PASS
- Exact total-variation and sine-integral tail bound on $[120, \infty)$: $|h(x)| \le 1134879 / 2^{20} < 1.17501754853$
- Rigorous 128-bit fixed-point integer FFT ($19 \times N = 8192$) and degree-18 Taylor enclosures across `7,438` subcells covering $[0, 120]$: $\max |h(x)| \le 1.17501754852999 < 1.17501754853$
- Runtime: `4.442s`, Peak RSS: `44 MB`
- Planted-error negative controls: `8/8` rejected
