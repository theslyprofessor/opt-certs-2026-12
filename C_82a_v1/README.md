# Constant 82a (Essential Minimum of the Zhang-Zagier Height): Certified Lower Bound

## Result

We establish a strict certified exact rational improvement on the lower bound for the essential minimum $C_{82}$ of the Zhang-Zagier height $h_Z(\alpha) = h(\alpha) + h(1-\alpha)$:

$$C_{82} \;\ge\; \frac{62458159}{250000000} \;=\; 0.249832636$$

| Metric | Value |
|---|---|
| Previous live record (`[Son2026j]`) | `124916307 / 500000000 = 0.249832614` (`K = 4096` trigonometric measure, `197,215` panels) |
| **New certified lower bound** | **`62458159 / 250000000 = 0.249832636`** |
| **Strict improvement** | **`+2.20e-8`** (closing **52.3%** of the remaining gap to the 4-polynomial continuous equilibrium limit `0.2498326561`) |
| Certified Arb floor | `0.2498326360027194 +/- 4.85e-17` (margin `+2.719e-12`) |
| Certificate size | `c82_lower_poisson.json`, `50,128` bytes (`M = 656` Gaussian-rational Poisson poles, `4` primitive irreducible polynomials) |
| Degree budget $B$ | `5102074174186957 / 10000000000000000 = 0.510207417419 < 1` (exact) |
| Total measure mass $L$ | `108414106495537 / 1250000000000000 = 0.086731285196 > 0` (exact) |
| Verifier runtime | `17.83s` (`13.70s` energy + `4.09s` across `1,958` adaptive panels, max depth `9`, 10 workers) |
| Planted negative controls | `9 / 9` strictly rejected |
| AST audit (`verify_c82_poisson.py`) | `0` `ast.Assert`, `0` float literals, `0` `float()` calls |

## Mathematical Method: Poisson-Kernel Signed Measures

Prior lower-bound records (`[K2026]`, `[Son2026a]`, `[LaV2026a]`, `[Du2026-82a-LB]`, `[Son2026j]`) approximate the equilibrium measure on the unit circle $\mathbb{T}$ by a truncated Fourier cosine series of degree $K \le 4096$, which converges slowly ($O(1/K)$) at the endpoints of the 6 disjoint support arcs and incurs an $O(K^2)$ curvature penalty during panel certification.

Here we replace the global trigonometric series by a finite linear combination of conjugate-symmetric **Poisson-kernel measures** on $\mathbb{T}$:

$$d\nu(e^{it}) = \sum_{k=1}^M w_k \, \frac{1}{2}\left(\frac{1 - |\zeta_k|^2}{|e^{it} - \zeta_k|^2} + \frac{1 - |\zeta_k|^2}{|e^{it} - \bar\zeta_k|^2}\right)\frac{dt}{2\pi}, \qquad \zeta_k = \frac{p_k + i r_k}{q_k} \in \mathbb{D}, \quad p_k^2 + r_k^2 < q_k^2.$$

Because $\nu$ has a $C^\infty$ density on $\mathbb{T}$ with total mass $L = \sum_k w_k > 0$, the symmetrized signed measure $\sigma = \frac{1}{2}(\nu_{\mathbb{T}} + \nu_{1-\mathbb{T}})$ has finite logarithmic energy and continuous potential $\frac{1}{2}V(z)$, where by the Poisson integral formula:

$$U_\zeta(z) = \int_{\mathbb{T}} \log|z - e^{it}|\, d\nu_\zeta(t) = \begin{cases} \log|z - \zeta|, & |z| \ge 1, \\ \log|1 - z\bar\zeta|, & |z| \le 1. \end{cases}$$

By conditional positive-definiteness of the logarithmic kernel on compactly supported mass-zero signed measures, the resultant bound for primitive $Q_j(z(1-z))$, Northcott's theorem, and the superharmonic minimum principle (guaranteed by the exact degree budget $B = L + \sum_j c_j \deg(Q_j) < 1$), we have:

$$C_{82} \;\ge\; \min_{t \in [0, \pi]} \left[ \log^+|1 - e^{it}| - V(e^{it}) - \sum_{j=1}^4 c_j \log|Q_j(e^{it}(1 - e^{it}))| + E \right],$$

where $E = \frac{1}{2L}(I_{\text{direct}} + I_{\text{cross}})$ with exact closed-form direct self-energy

$$I_{\text{direct}} = \sum_{j,k=1}^M \frac{w_j w_k}{2}\big(\log|1 - \bar\zeta_j\zeta_k| + \log|1 - \zeta_j\zeta_k|\big).$$

Every potential term reduces algebraically to a pure-real quadratic in $c = \cos t \in [-1, 1]$, represented in exact `fmpq` completed-square form $q_2(c - c_*)^2 + \Delta$ ($\Delta > 0$) to eliminate interval dependency, and certified using 5th-order (`F`) and 7th-order (`I_cross`) `python-flint` `arb_series` Taylor models at 128-bit Arb precision.

## Files and Checksums

- `c82_lower_poisson.json` (`50,128` bytes): SHA-256 `c2fea7c9cff0fc1c796cbc8335ef0226546ee60a70c1ed7bd4f248721d16cbab`
- `verify_c82_poisson.py` (`24,897` bytes): SHA-256 `d6097ff3e249f865c9c0b72333d69bf290fd0a5977d2672592ebabc282d53869`
- `opt_poisson_fast.py`: Energy-preconditioned L-BFGS-B log-sum-exp search script
- `export_cert.py`: Exact-integer JSON certificate exporter

## Reproduction

```bash
.venv/bin/python verify_c82_poisson.py c82_lower_poisson.json --workers 10 --controls
```
