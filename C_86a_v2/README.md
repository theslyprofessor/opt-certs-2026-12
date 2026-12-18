# Certified Upper Bound for the Schur-Siegel-Smyth Trace Constant (`C_86a <= 1.8054590834`)

## Theorem

Let $\mathcal{A}$ denote the set of totally positive algebraic integers and let

$$C_{86} := \liminf_{\alpha \in \mathcal{A}} \frac{\mathrm{tr}(\alpha)}{\deg(\alpha)}$$

be the Schur-Siegel-Smyth trace constant (`teorth/optimizationproblems` Row `86a`). Then

$$C_{86} \;\le\; \frac{189316144246199306759}{104857620971533631488} \;=\; 1.805459083394560\ldots \;<\; 1.8054590834.$$

This strictly improves the best prior live upper bound `[NW2026-86aC]` ($762288471190493457847571192915 / 422212465065984065788144779264 = 1.805461785860258\ldots$) by $-2.702465 \times 10^{-6}$, improves `[Son2026-86a-ub]` ($1.805464685056\ldots$) by $-5.601602 \times 10^{-6}$, and improves `[Pat2026d]` ($1.805483736340\ldots$) by $-2.465295 \times 10^{-5}$.

## Method: Piecewise Chebyshev-First-Kind Spectral Measure

By Smith's sufficiency criterion (`[Smi24]`, Proposition 5.15 and Theorem 1.5; `[SO24]`, Corollary 1.6), if $\mu$ is a compactly supported positive Borel measure on $(0, \infty)$ of mass $m = \mu((0, \infty)) > 0$, and $A = \{Q_0, \dots, Q_{M-1}\} \subset \mathbb{Z}[x]$ is a finite set of distinct monic irreducible integer polynomials with rational weights $b_q > 0$ satisfying:

1. $\sum_{q=0}^{M-1} b_q \deg(Q_q) < m$,
2. $\int \log|Q_q(x)| \, d\mu(x) > 0$ for every $q \in \{0, \dots, M-1\}$, and
3. $f(x) := U_\mu(x) - \sum_{q=0}^{M-1} b_q \log|Q_q(x)| \ge 0$ for every $x \in \operatorname{supp}(\mu)$, where $U_\mu(x) = \int \log|x - t| \, d\mu(t)$,

then $f(z) \ge 0$ on all of $\mathbb{C}$ by the minimum principle for harmonic functions (since $m - \sum_q b_q \deg(Q_q) > 0$ ensures $f(z) \to +\infty$ as $|z| \to \infty$, and $f(z) \to +\infty$ at every root of every $Q_q$), and consequently

$$C_{86} \;\le\; \frac{1}{m} \int x \, d\mu(x).$$

Prior upper-bound certificates (`[Pin26b]`, `[Pat2026d]`, `[Son2026-86a-ub]`, `[NW2026-86aB]`, `[NW2026-86aC]`) discretized $\mu$ using 5,420 to 7,873 piecewise-linear hat knots. Because the true equilibrium density vanishes like $\sqrt{(t - a_r)(b_r - t)}$ at the endpoints of each support component between consecutive real roots of $\prod_{Q \in A} Q$, piecewise-linear hat bases incur significant endpoint discretization error.

We replace the 5,420-knot hat mesh with a **piecewise Chebyshev-first-kind spectral density** supported on $R = 167$ pairwise-disjoint closed dyadic-rational intervals $[a_r, b_r] \subset (0, \infty)$, each lying strictly between consecutive real roots of the $M = 27$ auxiliary polynomials:

$$d\mu_r(t) = \frac{P_r(u)}{\pi\sqrt{1 - u^2}} \, du, \qquad u = \frac{t - c_r}{h_r} \in [-1, 1], \qquad P_r(u) = \sum_{k=0}^{K_r - 1} \alpha_{r,k} T_k(u),$$

where $c_r = (a_r + b_r)/2$, $h_r = (b_r - a_r)/2$, and $K_r \in \{8, 10, 12, 14, 16, 20\}$ (2,378 total rational spectral coefficients across 167 intervals, vs. 5,420 knots in `[NW2026-86aC]`).

### Closed-Form Potentials and Moments

For each component $\mu_r$, all required moments and logarithmic potentials have exact closed forms:

- **Mass and first moment (exact rational arithmetic):**
  $$m_r = \alpha_{r,0}, \qquad \int_{a_r}^{b_r} t \, d\mu_r(t) = \alpha_{r,0} c_r + \frac{1}{2} \alpha_{r,1} h_r.$$
- **Self-potential for $x \in [a_r, b_r]$ ($u = (x - c_r)/h_r \in [-1, 1]$):**
  $$U_{\mu_r}(x) = \alpha_{r,0} \log\!\left(\frac{h_r}{2}\right) - \sum_{k=1}^{K_r - 1} \frac{\alpha_{r,k}}{k} T_k(u), \qquad U_{\mu_r}'(x) = -\frac{1}{h_r} \sum_{k=1}^{K_r - 1} \alpha_{r,k} U_{k-1}(u).$$
- **Exterior potential for $x \in \mathbb{C} \setminus [a_r, b_r]$ ($z = (x - c_r)/h_r$, $w = z \pm \sqrt{z^2 - 1}$ with $|w| > 1$, $\zeta = w^{-1}$):**
  $$U_{\mu_r}(x) = \alpha_{r,0} \log\!\left(\frac{h_r |w|}{2}\right) - \sum_{k=1}^{K_r - 1} \frac{\alpha_{r,k}}{k} \operatorname{Re}(\zeta^k).$$
- **Positivity of the density:** $d\mu_r \ge 0$ on $[a_r, b_r]$ holds whenever $P_r(u) > 0$ for all $u \in [-1, 1]$, which is certified algebraically in exact integer arithmetic by Sturm's theorem.

## Summary of Certified Quantities

| Quantity | Certified Value |
| --- | --- |
| Exact rational upper bound $T/m$ | `189316144246199306759/104857620971533631488` |
| Decimal expansion (15 digits) | `1.805459083394560...` (`< 1.8054590834`) |
| Prior live record `[NW2026-86aC]` | `762288471190493457847571192915/422212465065984065788144779264` (`1.805461785860258...`) |
| Strict margin below `[NW2026-86aC]` | `-2.702465e-6` |
| Support intervals / spectral coefficients | `167` disjoint dyadic intervals, `2,378` exact rational coefficients |
| Auxiliary polynomials | `27` distinct monic irreducible integer polynomials (`191` real roots + `16` complex conjugate pairs = `223` roots) |
| Exact degree-sum ratio $\sum_q b_q \deg(Q_q)/m$ | `0.9023589879 < 1` |
| Certified $\min_q \int \log\|Q_q\|\, d\mu$ | `>= 3.8335e-8 > 0` |
| Certified $\min_{x \in \operatorname{supp}(\mu)} f(x)$ | `> 0` across all `167` intervals (`72,243` certified panels) |
| Certificate file size | `101,186` bytes (`cert_c86a_v2.json`, zero JSON floats) |

## Verification Architecture

`verify_c86a_v2.py` is a standalone, pure Python standard-library verifier containing zero float literals, zero `float()` calls, and zero `assert` statements anywhere in its AST. It performs four verification stages:

1. **Layer A (Exact Rational & Integer Algebra):** Parses all rationals as exact `Fraction` objects; verifies interval ordering and disjointness; verifies exact $m$, $T$, $T/m$, and $T/m < \text{NW2026-86aC}$; verifies $\sum_q b_q \deg(Q_q) < m$; verifies $P_r(u) > 0$ on $[-1, 1]$ for all 167 intervals via exact integer Sturm sequences; verifies irreducibility of all 27 monic polynomials over $\mathbb{Z}[x]$ via Rabin's test in $\mathbb{F}_p[x]$ ($p \le 109$); and certifies all 223 roots of $A$ (exact sign-change brackets disjoint from $\operatorname{supp}(\mu)$ for all 191 real roots, and exact Rouche theorem disks for all 16 upper-half-plane complex roots, with pairwise disjointness and degree-count checks).
2. **Layer B (Rigorous 80-bit Fixed-Point Interval Arithmetic, Auxiliary Integrals):** Sums closed-form exterior Chebyshev potentials over all 167 intervals and all certified root boxes/disks to certify $\int \log|Q_q(x)| \, d\mu(x) > 0$ for all $q = 0, \dots, 26$.
3. **Layer C (Rigorous 80-bit Fixed-Point Interval Arithmetic, Support Positivity):** For each support interval $[a_r, b_r]$, splits exterior intervals into near ($|s - r| \le 4$) and far ($|s - r| > 4$). Far-field potentials are enclosed on coarse sub-cells by cubic Hermite interpolation with exact fourth-derivative remainder bounds ($U_{\mu_s}^{(4)}(x) = -6 \int (x-t)^{-4} d\mu_s(t)$); near-field potentials, self-potentials (with cell-specific interior derivative bounds $|U_m'(u)| \le \min(m(m+1)(m+2)/3, (m+1)(1+|u|)/(1-u^2))$), and zero-wrapping root-sum polynomial derivatives are combined in adaptive mean-value bisection across all 167 intervals (`72,243` accepted panels).
4. **Layer D (Planted-Error Negative Controls):** Executes 6 adversarial certificate mutations (`NC1_BOUND_TAMPER`, `NC2_DEG_SUM`, `NC3_POLY_REDUCIBLE`, `NC4_DENSITY_NEG`, `NC5_ROOT_BOX_TAMPER`, `NC6_SUPPORT_POS_FAIL`) and confirms `6/6` are strictly rejected at their target checks.

## Reproduction

```bash
python3 -W error verify_c86a_v2.py
```

Expected wall-clock runtime: `~15.5s` total (`~12.9s` certificate verification + `~2.6s` for all 6 negative controls) on a 10-core Apple Silicon host.

## References

- `[Smi24]` A. Smith, *Algebraic integers with conjugates in a prescribed distribution*, Annals of Mathematics **200** (2024), no. 1, 71-122.
- `[SO24]` N. Talebizadeh Sardari and B. J. Orloski, *A quantitative converse of Fekete's theorem*, arXiv:2304.10021 (2024).
- `[Son2026-86a-ub]` Sonny, *Certified upper bound $C_{86} \le 1.8054646851^*$*, `SonnyChecksIn/sss-trace-upper-bound-86a` (2026).
- `[NW2026-86aC]` D. Wright (NIGHTFALL), *Rational reweighting of the trace certificate with tighter margins* ($C_{86} \le 1.8054617859^*$), `d3lefts/d3lefts` (2026).
