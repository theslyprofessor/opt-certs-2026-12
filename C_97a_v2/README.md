# Reciprocal Fourier Extremal Constant at A = 4 (`C_97a >= 12500000000 / 14687719357`)

Standalone pure-Python 3 standard-library zero-float certificate and verifier proving the unconditional dual Fourier uncertainty bound

$$\mathcal{C}^{+}(4) \le \frac{117501754856}{10^{11}} = \frac{14687719357}{12500000000} = 1.17501754856$$

and hence for the reciprocal constant $C_{97a} = 1 / \mathcal{C}^{+}(4)$ (`teorth/optimizationproblems` constant `97a`):

$$C_{97a} \ge \frac{12500000000}{14687719357} = 0.8510511193858454\ldots$$

## Comparison to Prior Bounds

| Reference | Lower bound on $C_{97a}$ | Upper bound on $\mathcal{C}^{+}(4)$ | Improvement of v2 on $C_{97a}$ |
| --- | --- | --- | --- |
| Live merged `[Tir2026-97a]` | $10^{11}/117501755021 = 0.8510511181907702\ldots$ | $1.17501755021$ | $+1.1951 \times 10^{-9}$ ($\Delta \mathcal{C}^{+} = -1.65 \times 10^{-9}$) |
| Open PR #1039 (`d3lefts`) | $0.85105111820996\ldots$ | $< 1.175017549944\ldots$ | $+1.1759 \times 10^{-9}$ |
| **This certificate (`C_97a_v2`)** | **$12500000000/14687719357 = 0.8510511193858454\ldots$** | **$1.17501754856$** | **Closes 81.41% of PR #1039 to `[Abd2026c]` gap** |
| Primal upper bound `[Abd2026c]` | $< 0.8510511196544389855\ldots$ | $> 1.1750175481891619577\ldots$ | Remaining gap: $2.6859 \times 10^{-10}$ |

## Mathematical Construction

By the bounded-dual lemma (Gaussian regularization and Plancherel), any even function $\psi \in L^1(\mathbb{R}) + L^2(\mathbb{R})$ satisfying $\psi(t) = 1$ on $(-1, 1)$ and $-3 \le \psi(t) \le 1$ on $|t| > 1$ with $h = \widehat{\psi} \in L^\infty(\mathbb{R})$ obeys $\mathcal{C}^{+}(4) \le \operatorname{ess\,sup}_{x \ge 0} |h(x)|$.

The exact rational witness `certificate_c97a_v2.json` uses:
- Extended support cutoff $T = 32$ with $2{,}622$ piecewise-linear segments ($2{,}722$ rational endpoint values in $[-3, 1]$) on a graded dyadic grid ($\Delta t = 1/128$ on $[1, 10]$, $\Delta t = 1/64$ on $[10, 32]$) with $99$ exact jump discontinuities aligned to zeros of $\widehat{G}^{*}$.
- $K = 20$ rational sine-tail terms $\psi(t) = \sum_{k=1}^{20} a_k \sin(2\pi y_k t) / (\pi t)$ for $|t| > 32$, with jump frequencies $y_k$ aligned to the zeros of the `[Abd2026c]` primal witness $G^{*}$ and $\sum_{k=1}^{20} |a_k| \approx 32.6880 < 32\pi \approx 100.5310$ (certified in exact `Fraction` arithmetic via Machin's formula for $\pi$), so $|\psi(t)| \le 1$ on $|t| > 32$.

## Checksums (SHA-256)

```
741286ae0ee7b8348c587709f305238e8d6c2d8bae829498905ed0ac8e447273  certificate_c97a_v2.json
9a58d1fe99ae8d66c0aab3a67ef4452a1e3218bef9ae3c62b47bdf9ef14dfbb2  verify_c97a_v2.py
```

## Verification

Run the standalone pure-Python 3 stdlib zero-float verifier (self-AST verified for zero `float`/`complex` literals, zero forbidden calls/imports, zero true-division `/`, and zero `assert` statements):

```sh
python3 -W error -O -I verify_c97a_v2.py certificate_c97a_v2.json --all
```

Verified on ARM64 macOS:
- Self-AST zero-float / zero-math / zero-Div / zero-Assert gate: PASS
- Exact admissibility on $[-1, 1]$, $[1, 32]$, and $(32, \infty)$: PASS
- Exact total-variation and sine-integral tail bound on $[120, \infty)$: $|h(x)| \le 1134880 / 2^{20} \approx 1.0823 < 1.17501754856$
- Rigorous 128-bit fixed-point integer FFT ($19 \times N = 8192$) and degree-18 Taylor enclosures with dynamic exact Lagrange remainders and 2nd-order centered-form adaptive bisection across $6{,}955$ subcells covering $[0, 120]$: $\max |h(x)| \le 1.17501754855982 < 1.17501754856$
- Standalone runtime: ~3.95s (`python3 -W error verify_c97a_v2.py`), Peak RSS: ~40-43 MB
- Planted-error negative controls: 8/8 rejected (including tightening the bound by $10^{-11}$ to $117501754855 / 10^{11}$)
