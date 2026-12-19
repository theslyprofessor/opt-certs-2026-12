# Constant 36a: Tighter Pure Three-Point Upper Bound for Sphere Packing in $\mathbb{R}^4$

## Result

- **New certified upper bound:** $\Delta_4 \le \frac{633156740353}{1000000000000} = 0.633156740353$
- **Exact rational evaluation:** $\frac{5569305585779430696499519527}{8796093022208000000000000000} \approx 0.633156740352596$
- **Strict improvement over live `#1` (`[NW2026-36a]`, $0.633175978821$):** $-\frac{4809617}{250000000000} = -0.000019238468$
- **Strict improvement over `[Son2026-36a]` (`#930`, $0.633338969$):** $-\frac{182228647}{1000000000000} = -0.000182228647$
- **Strict improvement over `[CdLS2022]` ($0.636108$):** $-0.002951259647$

This compares strictly against the tabled pure truncated three-point benchmark in `constants/36a.md` (zero external Voronoi-cap or neighbor-count assumptions).

## Mathematical Method

Starting from Sonny's pinned decoupled-origin cyclic truncated three-point certificate (`cert_36a.json`, SHA-256 `6b4593b08ac65868048d631ef1cef51e47cd57a3d04e8e9f121d3a8293de9fb6`, geometry $\rho_0 = 9$, $\rho_1 = 256/9$, $\beta = 1/4$, harmonic degree $L = 16$, radial Chebyshev degree $m = 9$):

1. **Exact positive homogeneous scaling of the annulus kernel ($\lambda = 19989/20000 > 0$):** Both 3D triangle sign functions in the decoupled-origin cyclic truncated three-point formulation (all-short $F_{\mathrm{short}}(u,v,w)$ and far-opposite $\tilde{k}(u,v,\tau)$) are strictly homogeneous of degree $1$ in the annulus subblocks $A_{\mathrm{sub}}^{(l)}$ ($l = 0, \dots, 16$) and independent of the two-point polynomial $f_2$ and origin column $(c_0, b)$. Scaling all annulus subblocks by $\lambda > 0$ therefore preserves strict negativity on both 3D domains identically, transferring Layers 4 and 5 exactly.
2. **Higher two-point Laguerre degree ($D_2 = 43$, up from $35$):** Re-optimizes the normalized radial Laguerre expansion $P(z) = \sum_{k=0}^{43} c_k L_k^{(1)}(z)/(k+1)$ jointly with the origin column $(c_0, b)$ via a well-conditioned $y = Q_0^{-1/2} b$ Schur-complement SOCP (`CLARABEL`) with exact Laguerre colleague-matrix root cutting planes and quadratic local-peak refinement on $[\rho_0, \rho_1]$.
3. **Zero-float exact rationalization:** Rounds $(c, b)$ to dyadic rationals ($2^{-52}$), enforces $Q(0) = 1$ exactly, and sets $c_0 > b^T (\lambda Q_0)^{-1} b$ via exact rational Gaussian elimination over $\mathbb{Q}$.

## Verification

Requires Python 3 with `python-flint==0.9.0`:

```bash
.venv/bin/python verify.py
```

Optional cross-check against Sonny's pinned `verify.py` (Layers 0-3, or add `--full` for full ~12-minute 3D TM3 replay):

```bash
.venv/bin/python verify.py --base ref/sonny/cert_36a.json --sonny-checker ref/sonny/verify.py
```

### Verification Summary (`verify.py`)

- **AST audit:** `0` `assert` statements
- **Layer 0 & Transfer:** Exact rational zero-float JSON, exact geometry match, exact homogeneity check $A_{\mathrm{sub}}^{\mathrm{new}} = \frac{19989}{20000} A_{\mathrm{sub}}^{\mathrm{base}}$, exact objective identity
- **Layer 1 (Exact $\mathbb{Q}$ $LDL^T$):** PASS across all 17 blocks (`min pivot = 1.542e-16`)
- **Layer 2A (Exact integer Sturm over $\mathbb{Z}[x]$):** PASS (`0` roots of $Q(w)$ on $(0, \infty)$, `0` roots of $P(z)$ on $(\rho_1, \infty)$)
- **Layer 2B (Independent exact rational Bernstein subdivision over $\mathbb{Q}$):** PASS (`75` tail cells, `157` Fourier cells)
- **Layer 3 (256-bit `python-flint` Arb 1D pair bisection):** PASS (`739` cells, max depth `16`, max upper bound `-7.328e-11`)
- **Cross-check with Sonny's pinned `verify.py` Layers 0-3:** PASS (`layer3=(739, 16, -7.327682689083835e-11)`)
- **Planted-error negative controls:** `10/10` REJECTED (`NC1_overclaim`, `NC2_annulus_tamper`, `NC3_negative_scale`, `NC4_geometry_tamper`, `NC5_indefinite_origin`, `NC6a_sturm_fourier_sign`, `NC6b_bernstein_fourier_sign`, `NC7a_sturm_tail_sign`, `NC7b_bernstein_tail_sign`, `NC8_pair_positivity_bump`)
- **Runtime:** ~`1.8s` standalone (`3.4s` including Sonny's pinned `verify.py` cross-check)

## Files

- `overlay.json`: compact zero-float exact rational overlay certificate ($D_2 = 43$, $\lambda = 19989/20000$)
- `winner_cert.json`: full reconstructed zero-float exact rational certificate
- `verify.py`: self-contained Harness^2 exact verifier with 10 planted-error negative controls
- `solve_cp.py`, `find_winner.py`: reproducible SOCP + colleague-root cutting-plane solver scripts
