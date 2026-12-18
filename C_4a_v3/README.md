# C_4a_v3: Ternary Cap Set Constant Lower Bound

Certified lower bound on the ternary cap set growth constant $C_4$:

$$C_4 > \frac{89217293}{40000000} = 2.230432325$$

## Comparison vs Prior Records

| Record | Exact Rational | Decimal | Gain vs PR #1130 (`[Don2026-4a-v2]`) |
| --- | --- | --- | --- |
| `[Tir2026-4a]` (live `4a.md`) | `1393572713/625000000` | `2.2297163408` | `-7.151343e-4` |
| `C_4a_v2` (banked) | `11148583831/5000000000` | `2.2297167662` | `-7.147089e-4` |
| `[L2026]` (`arXiv:2611.30110v2`) | `2230431461/1000000000` | `2.230431461` | `-1.41e-8` |
| PR #1122 (`d3lefts`) | `223043147368/100000000000` | `2.23043147368` | `-1.42e-9` |
| PR #1130 (`[Don2026-4a-v2]`) | `22304314751/10000000000` | `2.2304314751` | `0` |
| **`C_4a_v3` (this bundle)** | **`89217293/40000000`** | **`2.230432325`** | **`+8.499e-7` (61.3x PR #1130's gain over Lu v2)** |

## Mathematical Proof Summary

This bound works strictly inside ZeHua Lu's Theorem 1.1 (`arXiv:2611.30110v2`), preserving Lu's verbatim `tables.json` (SHA-256 `d16da24a2cca4162cc6371b3d47009007a584d21e3bf7f8b7e1f9d9999afee8f`), all 187 stars (400 edges), both adjacent guard layers (`tot = 95437/65536`), all 23 extra mixed pairs (`closure = {eef: 69, eff: 69, efg: 105, fff: 23, ffg: 105, fgg: 183}`), and all `R-meets` / `L-overlap` / physical shape invariants.

Four assumption-preserving mathematical upgrades raise the certified lower bound by `+8.640e-7` over Lu v2 (`+8.499e-7` over PR #1130):

### 1. Fifth-Moment Convex-Tangent Lower Bound on $\mathbb{E}_*[-\log(1 - D)]$

In `assembly.tex` Eq. (D), the packet deduction is $D = u_+(1 - t^{-9 m_+}) + u_-(1 - t^{-9 m_-}) \in [0, 1)$, where $m_+$ and $m_-$ are independent given the sign orientations $\sigma$. Prior work (`[L2026]`, PR #1122, PR #1130) bounded $\mathbb{E}_*[-\log(1 - D)]$ using only the first two moments $(X_1, X_2)$.

Write the exact power series as:

$$-\log(1 - D) = D + \frac{D^2}{2} + \frac{D^3}{3} + D^4 R_4(D), \qquad R_4(y) = \sum_{m=0}^{\infty} \frac{y^m}{m + 4}.$$

For truncation degree $M = 60$, let $P_{4, 60}(y) = \sum_{m=0}^{59} y^m / (m + 4) \le R_4(y)$ on $[0, 1)$. Because every coefficient is positive, $P_{4, 60}$ is strictly increasing and convex on $[0, 1)$. Hence for any anchor $y_0 \in [0, 1)$ and all $D \in [0, 1)$:

$$-\log(1 - D) \ge D + \frac{D^2}{2} + \frac{D^3}{3} + \alpha(y_0) D^4 + \beta(y_0) D^5,$$

where $\alpha(y_0) = P_{4, 60}(y_0) - y_0 P'_{4, 60}(y_0)$ and $\beta(y_0) = P'_{4, 60}(y_0)$. On the grid $y_0 = i / 500$ for $0 \le i \le 294$, the verifier explicitly checks $\alpha(y_0) > 0$ and $\beta(y_0) \ge 0$ in exact rational arithmetic for every anchor, so conservative integer lower bounds on all five moments $(X_1, X_2, X_3, X_4, X_5)$ yield a rigorous lower bound on $\mathbb{E}_*[-\log(1 - D)]$.

By orientation reversal symmetry between $(u_+, m_+)$ and $(u_-, m_-)$, the five conditional moments are:
- $X_1 = \frac{2}{Z_X} \mathbb{E}_\sigma[W u_+ d_1(j)]$
- $X_2 = \frac{2}{Z_X} \mathbb{E}_\sigma[W (u_+^2 d_2(j) + u_+ u_- d_1(j) d_1(b-j))]$
- $X_3 = \frac{2}{Z_X} \mathbb{E}_\sigma[W (u_+^3 d_3(j) + 3 u_+^2 u_- d_2(j) d_1(b-j))]$
- $X_4 = \frac{2}{Z_X} \mathbb{E}_\sigma[W (u_+^4 d_4(j) + 4 u_+^3 u_- d_3(j) d_1(b-j) + 3 u_+^2 u_-^2 d_2(j) d_2(b-j))]$
- $X_5 = \frac{2}{Z_X} \mathbb{E}_\sigma[W (u_+^5 d_5(j) + 5 u_+^4 u_- d_4(j) d_1(b-j) + 10 u_+^3 u_-^2 d_3(j) d_2(b-j))]$

where $d_k(j) = \mathbb{E}[(1 - t^{-9 m})^k \mid j]$ is computed in exact integer arithmetic up to tag cap $n_{\text{cap}} = 12$ and propagated to packet width $W = 207$. Upgrading from $K = 2$ to $K = 5$ recovers `+2.80e-6` in the packet return $G$.

### 2. Joint Re-Optimization of Stationary Law, $J$, Packet Width $W$, and Tilt $t$

In `chain.tex` Section 6.2, the stationary parameters $(x, y, p, u, v, r)$ and marked-input frequency $J = 1/\zeta$ (`J >= 41`) are free rational inputs satisfying $\min(q) > 0$ and the bootstrap loss bound (`assembly.tex` Lemma `bootstrap`, which remains valid verbatim since $\pi_M \zeta \log \eta'$ has loss $< 4$ for every $J \ge 41$ and $B = 2300$). Joint optimization of $L + G$ yields:
- $W = 207$, $t = 26181 / 25000 = 1.04724$, $J = 3327$
- $x = 0.05226272$, $y = 0.04970677$, $p = 0.51047286$, $u = 0.16779382$, $v = 0.33515325$, $r = 1.16058277$

Re-optimizing $J$ from $4528$ to $3327$ alone contributes `+6.4e-6` to $L + G$.

### 3. Tighter Dyadic Quotient Exponent and Exact Balanced-Hole Layouts

- Certified dyadic exponent $\gamma = 200713030647 / 2^{38} < \log_3(2.230432325)$ (verified strictly by `log_rat_lo(z) + gamma * log_rat_lo(1/3) > 0`).
- Exact balanced-hole layout ratios $W(j, B) / j^{B-1}$ verified by direct hole-count identity on all 8 mix lengths: `(57, 2319), (85, 2313), (107, 2310), (141, 2307), (182, 2305), (250, 2303), (639, 2301), (3327, 2300)`.

## Verification

Run the standalone pure-stdlib zero-float verifier:

```bash
python3 -W error verify_c4a_v3.py
```

Verified properties:
- Exit code `0` under `python3 -W error` in `17.344s` (full exact recomputation of all `155,346` packet histograms with conservative missing-mass tail bound, full `tables.json` audit, and all negative controls)
- AST audit: `0` float literals, `0` `float()` calls, `0` `assert` statements, stdlib-only imports
- Exact certified margin: `L + G + 36 * log(1 / z) > +4.9199943e-8 > 0`
- `7/7` planted-error negative controls rejected (`NC1_unreachable_z` at `2.230432331`, `NC2_invalid_gamma`, `NC3_tables_sha_tamper`, `NC4_invalid_layout_B`, `NC5_extra_join_tamper`, `NC6_layer_gap_tamper`, `NC7_tangent_sign_tamper`)

## SHA-256 Checksums

- `c4a_v3_cert.json`: `7c3db033aef5bfec777d50e45396cf9d45deb0a319d19aa9415174da94bb2b17`
- `tables.json`: `d16da24a2cca4162cc6371b3d47009007a584d21e3bf7f8b7e1f9d9999afee8f`
- `verify_c4a_v3.py`: `5506803412ff028a5f051b6bcc1dd53e17a0017e329ea37233ba261b2bdc9e26`
