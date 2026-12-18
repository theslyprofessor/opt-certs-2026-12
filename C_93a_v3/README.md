# C_93a (1D Positive Sign Uncertainty Constant) Unconditional Upper Bound v3

## Certified Upper Bound

- **Radius**: `r = 22029 / 40000 = 0.550725`
- **Upper bound**: `C_93a = A_+(1)^2 <= r^2 = 485276841 / 1600000000 = 0.303298025625`
- **Margin over live record `[Tir2026-93a]` (`0.3033048105949456`)**: `-6.784970e-6` (exact: `-530075777 / 78125000000000`)
- **Margin over open PR #1115 (`0.3033047602801489090624`)**: `-6.734655e-6` (exact: `-1052289867017041 / 156250000000000000000`)
- **Margin over open PR #1045 (`0.30330476024324992440408225`)**: `-6.734618e-6` (exact: `-26938472999697616329 / 4000000000000000000000000`)
- **Unconditional status**: Breaks strictly below `0.30330` with zero reliance on Sonny's `[Son2026i]` tail proof, `[BCK2026]` Lean tail proof, or any external library (Arb, FLINT, MPFR, GMP, NumPy, or C).

## Mathematical Construction

Previous bridge refinements (PR #1115 and PR #1045) added globally nonnegative self-Fourier kernels `H = f + F(f) >= 0` to Sonny's fixed `X = 180` witness `g`. By Bochner's theorem, any globally nonnegative self-Fourier kernel satisfies `H(b) <= H(0)`, imposing a hard ceiling `b^2 > 0.3033047505875975` on any nonnegative perturbation of Sonny's witness.

To break past `0.30330`, we construct a fresh unconditional self-Fourier witness `g(x) = F(g)(x)` over 3,828 exact dyadic-rational (`2^-44`) multi-scale Gaussian pairs spanning `X = 220`:

```
g(x) = sum_{j=1}^{3828} c_j [ exp(-pi a_j (x - s_j)^2)
                            + exp(-pi a_j (x + s_j)^2)
                            + (2 / sqrt(a_j)) exp(-pi x^2 / a_j) cos(2 pi s_j x) ].
```

Each basis function is real-valued, even, continuous, in `L^1(R)`, and an exact `+1` eigenfunction of the Fourier transform with kernel `exp(-2 pi i x xi)`. The 3,827 interior pairs are organized into 12 dyadic scales `a in {1/4, 1/2, 1, 2, 4, 8, 16, 32, 64, 128, 256, 512}` with exact rational uniform shift grids `s_k = s_0 + k * ds`, paired with a unique dominant tail pair `(a_T, s_T, c_T) = (1/700, 220, c_T > 0)` satisfying `a_T < 1 / 512 = 1 / a_max`.

## Proof Structure and Exact Verification

`verify_c93a_v3.py` certifies `g(0) < 0` and `g(x) > 0` for all `x in [r, inf)` from scratch in pure Python 3 stdlib (`int` and `Fraction` only, `2^80` dyadic ball arithmetic, zero float literals, zero `float()` calls, zero `assert` statements):

1. **Origin (`x = 0`)**: Exact dyadic-`2^80` evaluation certifies `g(0) <= -6.236595e-05 < 0`.
2. **Analytic tail (`[Y, inf)`, `Y = 235`)**: Because every non-tail pair satisfies `a_j > a_T`, `s_j <= s_T < Y`, and `1/a_j > a_T`, the ratios `exp(-pi a_j (x +- s_j)^2) / exp(-pi a_T (x - s_T)^2)` and `exp(-pi x^2 / a_j) / exp(-pi a_T (x - s_T)^2)` are all strictly decreasing on `[Y, inf)`. Exact dyadic evaluation at `Y = 235` certifies `M_tail >= +6.532127e-08 > 0`, proving `g(x) > 0` for all `x >= 235`.
3. **Interior (`[r, Y] = [22029/40000, 235]`)**: Partitioned into 6 zones (`3,424` contiguous blocks). On each block `[x_0 - h, x_0 + h]`:
   - Cosine sums on each uniform-grid scale are evaluated via integer Clenshaw recurrence with an exact Chebyshev impulse-response error bound `(|U_j(cos t)| <= j + 1)`.
   - Spatial Gaussians are expanded via their exact two-term Hermite-Taylor recurrence, with distant pairs bounded rigorously via precomputed `sum |c_k| exp(-pi a W_a^2)`.
   - Truncation remainders for all entire terms are bounded via Cauchy's integral estimate on `|w| = rho > h`, using `Re((z + w)^2) >= (|z| - rho)^2` for `|z| >= 2 rho` and `>= z^2 / 2 - rho^2` everywhere.
   - Adaptive Mean-Value-Form bisection certifies positivity across `88,132` leaves with global lower bound `min_lb >= +6.219539e-13 > 0`.
4. **Negative controls**: `8/8` planted-error mutations (tighter radius below zero crossing, bound below `r^2`, negative tail coefficient, invalid tail scale `a_T = 1/400`, positive origin, planted interior dip near `0.8`, planted deep-zone dip at `161.33`, and insufficient tail threshold `Y = 221`) are all rejected.

## Files

- `verify_c93a_v3.py`: Standalone pure Python 3 stdlib zero-float verifier (self-audits AST for zero float literals, zero `float()` calls, zero `assert` statements, zero banned imports).
- `cert_c93a_v3.json`: Exact rational grouped witness certificate (`51,326` bytes, SHA-256 `5e746396d70cc6277c86db4b0e76f1f5980182d2653b1748713c0ed8f2943729`, zero floating-point literals).

## Replay

```bash
python3 -W error verify_c93a_v3.py
```

Exits `0` with `0` warnings in `~18.1s`, `0` AST violations, and `8/8` negative controls rejected.
