# C_84b: Real Sum-Product Upper Bound <= 949471/500000 = 1.898942

## Record Summary

- **Constant**: `C_84b` (real sum-product exponent)
- **Certified upper bound**: `949471 / 500000 = 1898942 / 1000000 = 1.898942` (`c = 101058 / 1000000 = 0.101058`)
- **Live record on `main`**: `1.898969*` ([SDP2026c])
- **Open PR #1060**: `1.89896792*`
- **Open PR #1105**: `1.898963*`
- **Strict gain**:
  - Over live record (`1.898969`): `-0.000027` (`27 x 10^-6`)
  - Over open PR #1060 (`1.89896792`): `-0.00002592` (`25x` larger gain over live than PR #1060)
  - Over open PR #1105 (`1.898963`): `-0.000021` (`4.5x` larger gain over live than PR #1105)

## Mathematical Method

We retain the Lean 4 + Palomar-verified arithmetic supply (`SumSupply.fields`: unbounded-degree number fields with a real embedding, `nrRealPlaces <= d / 10^8`, `log(rootDiscriminant) <= 4.13867079`, and `d / 18` distinct prime ideals of norm `729`) and the signed prime-valuation code (`MarkGain`: log contributions `>= 0.9268169` for inputs and `<= 1.716404` for outputs) of [SDP2026c].

Our substantive improvement comes from generalizing the archimedean product-shell convex function itself, rather than keeping `G_0(x) = log(1 + e^x)` fixed and only tilting the sumset via a selection charge:

### 1. Generalized Convex Product Shell and Gibbs/KL Gain

In the complex-place shell framework (`SmoothShell`, `Rates`, `Envelope` of [SDP2026c]), let `x = log(|z|^2) in R` be the logarithmic squared-radius coordinate at each complex place, and let `G : R -> R` be any smooth convex function such that `G(x) - log(1 + e^x)` is bounded on `R`.

Define the Gibbs input law on `R`:
```
p_G(x) = exp(c x - 2 c s G(x)) / Z(G),    Z(G) = integral_{-inf}^{inf} exp(c x - 2 c s G(x)) dx.
```
Because `G` is convex, Jensen's inequality `G((x_1 + x_2)/2) <= (G(x_1) + G(x_2))/2` directly preserves the doubled product shell (`doubled` in `SmoothShell.lean`) with the exact same dilated law `p_dilated(x) = (1/2) p_G(x/2)`. All first moments (`H`, `M = E_G[x]`, `E = E_G[G(x)]`) cancel identically in `(2 - c) * mainRate - [(1 - c) * productRate + c * sumRate]`, yielding the exact per-complex-place margin:
```
margin = log Z(G) - (1 - c) * (log_rd - log pi) - c * (log C_tot + 2 s E_G[phi_rem])
         + (2 - c) * mark_in - mark_out - real_loss,
```
provided that a positive Gaussian mixture `M(z) = B * integral_0^1 tau^{s-1} exp(-a z tau) dtau + sum_j f_j exp(-r_j z)` (with total area cost `C_tot = B / (a (s - 1)) + sum_j f_j / r_j`) and a total radial charge `phi_tot = psi + phi_rem` satisfy
```
M((u + v)^2) >= ((1 + u^2)(1 + v^2))^{-s} * exp(-s * (phi_tot(u^2) + phi_tot(v^2)))   for all u, v >= 0.
```
Writing `G(x) = log(1 + e^x) + psi(L(x))` with `L(x) = 1 / (1 + e^x) in (0, 1)`, the Gibbs variational principle yields the exact identity
```
log Z(G) - 2 c s E_G[phi_tot - psi] = log(Beta(c, 2cs - c) * E_Beta[exp(-2 c s phi_tot)]) - D_KL(p_G || p_{phi_tot}).
```
Previously (`psi = 0`), the entire radial charge sat in `phi_rem`, leaving a strictly positive KL gap `D_KL(p_0 || p_{phi_tot})` (a second-order loss of `~ 2 c^2 s^2 Var(phi_tot)`). Moving the maximal convex projection `psi` directly into `G(x)` recovers this Jensen/KL gain while keeping the product-shell convexity argument completely intact.

### 2. Legendre Eigenfunction Convexity Certificate

Under the coordinate change `y = 2 L(x) - 1 = (1 - e^x) / (1 + e^x) in (-1, 1)`, a direct calculation gives
```
G''(x) = L(1 - L) * [ 1 + (1 - y^2) psi''(y) - 2 y psi'(y) ].
```
The differential operator `(1 - y^2) d^2/dy^2 - 2 y d/dy` is the Legendre operator, whose eigenfunctions are the Legendre polynomials `P_j(y)` with exact eigenvalues `-j(j + 1)`. Therefore, expanding
```
psi(L) = sum_{j=1}^{12} d_j (P_j(2L - 1) - 1_{j even})
```
gives the exact identity
```
G''(x) = L(1 - L) * Q(2L - 1),    Q(y) = 1 - sum_{j=1}^{12} j(j + 1) d_j P_j(y).
```
Strict convexity of `G` on all of `R` reduces to `Q(y) > 0` for all `y in [-1, 1]`, certified directly in 96-bit outward-rounded integer interval arithmetic (`min Q(y) >= 0.000016 > 0` across 743 subintervals).

### 3. Jointly Optimized Exponent, Shell, and Mixture Parameters

Jointly optimizing the exponent `s`, the 12-term Legendre convex perturbation `psi`, the 14-term Legendre total radial charge `phi_tot`, and the sparse Gaussian mixture yields:

- **Exponent**: `s = 141 / 125 = 1.128` (shifted down from `26/23 = 1.130435`).
- **Gamma-tail cutoff**: `a = 1 / 4 = 0.25`, `B = 222813 / 1000000` (`gamma_tail in [0.00100637, 0.00100638] > 0`, `R_cut = 24`).
- **8-atom Gaussian mixture**: rates `r in {0.0150, 0.0476, 0.1092, 0.2387, 0.7427, 2.2203, 6.4833, 21.7335}`, giving exact `C_tot in [8.648460, 8.648461]`.
- **Certified integrals**: converting `psi` and `phi_rem = phi_tot - psi` into the Chebyshev basis `T_k(2L - 1)` (eliminating monomial cancellation), applying an 8-term Taylor expansion of `exp(-2 c s psi(L))` with rigorous remainder `R_8 <= U^9 / 9! * exp(U)`, and evaluating exact `Fraction` `Beta(k - c, c)` moments `E[T_n(2L - 1)]` certifies:
  - `log Z(G) in [2.86043815, 2.86043816]`,
  - `toll = 2 s E_G[phi_rem] in [-0.05340010, -0.05340009]`,
  - `J_eff = C_tot * exp(toll) in [8.19874565, 8.19874566]`,
  - `margin in [0.0000018362, 0.0000018363] > 0.000001` (reserve margin).

## Verification

Run the standalone zero-float, zero-assert, pure-stdlib Python 3 verifier:

```bash
python3 -W error verify_c84b_v2.py
```

The verifier performs:
- **AST Self-Audit**: confirms 0 float literals, 0 `float()` calls, 0 float-math imports, and 0 `assert` statements.
- **Stage 1**: 1D interval bisection certifying `Q(y) > 0` for all `y in [-1, 1]` (`743` intervals), proving strict convexity of `G(x)` on `R`.
- **Stage 2**: Exact Chebyshev-basis `Beta(k - c, c)` moments + 8-term Taylor remainder certifying `log Z(G)`, `toll`, `C_tot`, and `J_eff` in 96-bit outward-rounded integer interval arithmetic.
- **Stage 3**: Certified `log Beta(c, c(2s - 1))` via Stirling's series with Stieltjes' remainder theorem, confirming `margin in [0.0000018362, 0.0000018363] > 10^{-6}`.
- **Stage 4**: Exact monotonicity of `sin(theta_u + theta_v)` and 2D interval bisection in compact `(L_u, L_v)` coordinates certifying the majorant for all `0 <= u <= v`, `u + v >= 24` (`169` boxes).
- **Stage 5**: Adaptive 2D branch-and-bound on `0 <= u <= v`, `u + v <= 24` using convexity of `log M(z)` and exact local Legendre second-derivative recurrences (`81,229` boxes, `6,505` unique `z` evaluations).
- **Negative Controls (7/7)**: rejects inflated `c`, non-convex `G(x)` (`Q(y) < 0`), deflated atom fees, broken tail cushion `B`, removed sub-cutoff atoms, corrupted radial charge `phi_tot`, and worse root discriminant `log_rd`.

Total runtime: ~11.6 seconds on macOS ARM64.

## Files

- `verify_c84b_v2.py`: Standalone zero-float, zero-assert, pure-stdlib Python 3 verifier.
- `witness_c84b_v2.json`: Exact rational parameters (`c`, `s`, `a`, `B`, `R_cut`, 8 atoms, 12 Legendre `psi` coefficients, 14 Legendre `phi_tot` coefficients, and cited [SDP2026c] constants).
- `README.md`: Mathematical proof summary and verification instructions.
