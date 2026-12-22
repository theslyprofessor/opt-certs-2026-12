# Complex Grothendieck Constant ($C_{10b} = K_G^{\mathbb{C}}$) Upper Bound Certificate v3

Certified exact rational upper bound:

$$
C_{10b} = K_G^{\mathbb{C}} \le \frac{140489687}{100000000} = 1.40489687
$$

Exact certified dyadic-$2^{112}$ enclosure:

- `Certified Q_0 lower`: `0.711796027346728`
- `Certified tail upper`: `0.000000000025059877`
- `Certified margin lo`: `0.711796019638354`
- `Exact certified K_G^C`: `1.404896869903930` (`< 140489687/100000000`)
- Improvement over `[Iqb2026x]` (`140489689/100000000 = 1.40489689*`, exact `1.404896885672877`): `-2.000e-8` on claimed bound (`-1.577e-8` on exact certified value).

## Construction Summary

Builds directly on the complex Gaussian rounding framework of `[Du2026-10b]`, `[Tir2026-10b]`, `[Tir2026-10b-v2]`, and `[Iqb2026x]`, using a convex mixture of `130` exact rational branches over denominator `10^14` at series cutoff `R = 640`:

- `128` sparse `RealRho` branches (`||P||_1 <= 1` exact, Cauchy circle covers over `[0, pi]` via MVT midpoint-angle bounds, including high-degree sparse 3-term cancellation branches targeting the residual modes `n in [2, 129]` that reduced `sum_{n=1}^{R-1} |Q_n|` from `5.05e-8` to `7.68e-9`).
- `1` damped monomial `DMono` branch (`P(s) = -(99/100) s`).
- `1` `SmoothZeroQuad` radial Gaussian branch (`41` dyadic Laguerre-Gaussian basis terms, `235` exact 2nd-order Taylor disk boxes on `[0, 400]` plus analytic infinite tail on `[400, inf)`).

## Verification

Pure Python 3 standard library verifier (`verify_c10b_v3.py`, zero floats, zero `assert` statements, outward-rounded dyadic `2^112` fixed-point arithmetic, Machin `pi`, `10/10` planted adversarial negative controls):

```bash
python3 -B -O -I -S verify_c10b_v3.py --cert cert_c10b_v3.json --self-test --ast-audit
```

## AI Disclosure

Optimization of the 130-branch mixture, certificate generation, and packaging were prepared with AI assistance under Nakul Tiruviluamala's direction, mathematical audit, and full local replay.
