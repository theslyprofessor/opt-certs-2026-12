# C_57c (Univalent Bloch Constant) Upper Bound Record: 6-Arc Domain

## Result

$$C_{57c} = B_u < \frac{2050837}{3125000} = 0.65626784$$

This improves strictly upon both the live record in `constants/57c.md` (`0.656268003882`, `[Tir2026-57c]`) and open PR #1047 (`0.65626800388134*`), achieving a gain of `1.63882e-7` over the live record (`1.6388134e-7` over PR #1047).

## Mathematical Construction

Following Wikstrom `[W2026]` Lemmas 7.1 and 7.2 (v2: Lemmas 8.1 and 8.2), we construct a new **6-arc** Goodman-core domain $D$ (extending the 5-arc family of `[W2026]` and `[GuptaC57c2026]` by adding a sixth harmonic-symmetry arc sprouting from the $\arg w = \pi/3$ Goodman slit and re-optimizing all six tips together with $R$):

- Outer radius: $R = 65043198 / 10000000 = 32521599 / 5000000 = 6.5043198$.
- Quotient map: $\Phi_R(t) = (R^6 + 1 - t - R^6 / t) / \Delta_R$ with $\Delta_R = \frac{9}{8} R^6 + 9$.
- Slit tree: $T = [0, 1] \cup \bigcup_{j=0}^{5} (\gamma_j \cup \overline{\gamma_j})$, where each $\gamma_j$ is parameterized by $z_j(\tau) = X_j(\tau) + i y_j \tau$ ($0 \le \tau \le 1$) with exact rational degree-24 Bernstein coefficients $X_{j,k}$ and exact rational heights $y_j > 0$.
- Domain: $D = \{0\} \cup \{w \in \mathbb{C} : w^3 \in A_R,\ \Phi_R(w^3) \notin T\}$, where $A_R = \{0 < |t| < R^3\} \setminus ([1, R^3] \cup [-R^3, -8])$.

By `[W2026]` Lemmas 7.1 and 7.2, $D$ is simply connected, $0 \in D$, and:
$$\left(\frac{\rho(D)}{r(D, 0)}\right)^3 = \rho(D)^3 \frac{\Delta_R\,\mathrm{cap}\,T}{R^6} \le \rho_0^3 \frac{\Delta_R}{4 R^6} \exp\left(-J + 2 \sum_{j=0}^{5} \varepsilon_j\right).$$

## Self-Contained Zero-Float Verification

Unlike earlier bounds that rely on external Arb / `python-flint` capacity checks, `verify_c57c_v2.py` certifies **every numerical and geometric ingredient from scratch** in pure Python 3 standard library (`int` and `Fraction` only, zero floats, zero external packages):

1. **Exact arc disjointness**: Certifies $R > 3$, distinct bases $b_j \in (0, 1)$, positive heights $y_j > 0$, and strict pairwise disjointness of all $\binom{6}{2} = 15$ arc pairs on $[0, \min(y_i, y_k)]$ via exact rational Bernstein de Casteljau subdivision.
2. **Capacity integral $J$**: Encloses $J \in [-0.00484683136039, -0.00484683134390]$ over an exact 410-panel dyadic partition of $[0, 1]$ using 128-bit outward-rounded pure-integer interval Taylor models of order $K_J = 6$.
3. **Variation integrals $\varepsilon_0, \dots, \varepsilon_5$**: Bounds $2 \sum_{j=0}^5 \varepsilon_j \le 1.4022 \times 10^{-9}$ over 650 certified dyadic panels (`[139, 88, 199, 81, 91, 52]`) using 128-bit outward-rounded complex integer-interval Taylor models of order $K_E = 4$ on the desingularized integrand $\tau \sqrt{-V_j(\sigma)}$, verifying $\mathrm{Re}(-V_j) > 0$ strictly on every subinterval ball.
4. **Inradius cover**: Certifies $\rho(D) \le 1000000001 / 1000000000 = 1 + 10^{-9}$ via a 1,942-leaf exact disjoint dyadic quadtree cover of $[0, 8]^2$ (`max_depth = 33`) and 25 unique arc boundary witnesses certified purely rationally via Rouche's theorem on $F(w) = \Phi_R(w^3)$ over $|w - w_0| \le 10^{-14}$.
5. **Final rational inequality**: Uses an exact rational Taylor upper bound for $\exp(-J_{\text{lo}} + 2\sum \varepsilon_j)$ to prove:
   $$\frac{\rho(D)}{r(D, 0)} \le 0.656267839781331 < \frac{2050837}{3125000} = 0.65626784.$$
6. **Negative controls**: Runs and rejects 8/8 negative controls (missing quadtree leaf, perturbed Rouche witness, out-of-range Goodman slit witness, rho tightened below 1, crossing arcs, missing capacity panel, perturbed arc causing variation blowup, and overly tight target).

## Files

- `verify_c57c_v2.py`: Standalone pure-stdlib zero-float Python 3 verifier.
- `candidate_6arc.json`: Exact rational 6-arc domain specification (`R`, heights `y`, and degree-24 Bernstein coefficients `X`).
- `c57c_v2_cert.json`: Exact dyadic quadtree cover (1,942 leaves), 25 Rouche arc witnesses, and exact dyadic capacity panel partitions.
- `README.md`: This summary.

## Usage

```bash
python3 -W error verify_c57c_v2.py
```

Exits 0 with 0 warnings, 0 floats, 8/8 negative controls rejected, in approximately 8 seconds.
