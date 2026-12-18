# Romanoff's Constant Lower Bound ($C_{45a}$, v2)

## Result

Unconditional Tier-1 lower bound (Selberg constant $8$, no unproved hypothesis, $C_0 \le 0.660161816$):

$$
\underline{d}(A) \ge \frac{111469243188700}{10^{15}} = 0.111469243188700 > 0.11146924.
$$

| Reference | Lower Bound (Tier 1, Selberg 8) | Primes | Gain vs [S2026d] |
| --- | --- | --- | --- |
| [CE2018] | `0.107648` | - | - |
| [E2026] | `0.111362*` (`0.111362415425114`) | 71 ($L_{4S}$) | `-4.644e-5` |
| [S2026d] | `0.11140885*` (`0.111408854619064`) | 71 ($L_{4S}$) | baseline |
| **This work (v2)** | **`0.11146924`** (`0.111469243188700`) | **81 ($L_{4S} \cup \mathcal{Q}$)** | **`+6.039e-5`** |

## Method: 81-Prime Modulus via the Phase-Averaged Multiplier Theorem

Eriksson's 71-prime 4-slice modulus $L_{4S}$ (10 slice groups + 21 coprime clusters, base period $P_{\mathrm{base}} = 245044800$ with 1008 divisors $g \mid P_{\mathrm{base}}$) excludes high-variance small primes whose orders divide $P_{\mathrm{base}}$ but couple multiple base groups (e.g. $q = 151$ with $\operatorname{ord}_{151}(2) = 15 = 3 \cdot 5$, $q = 71$ with $\operatorname{ord}_{71}(2) = 35 = 5 \cdot 7$, $q = 241$ with $\operatorname{ord}_{241}(2) = 24 = 8 \cdot 3$).

We extend $L_{4S}$ to an **81-prime modulus** $L^* = L_{4S} \cdot \prod_{q \in \mathcal{Q}} q$ by adding the 10 primes
$$
\mathcal{Q} = \{151, 71, 79, 241, 337, 97, 103, 331, 281, 631\}
$$
with orders $t_i = \operatorname{ord}_{q_i}(2) \in \{15, 35, 39, 24, 21, 48, 51, 30, 70, 45\}$, all dividing $P_{\mathrm{base}} = 245044800$.

For each $q_i \in \mathcal{Q}$, condition on the indicator $E_i = \mathbf{1}_{k_i \in \langle 2 \rangle \bmod q_i}$ ($\mathbb{P}(E_i = 1) = t_i / q_i$, $\mathbb{P}(E_i = 0) = (q_i - t_i)/q_i$). Given $E = (E_1, \dots, E_{10}) \in \{0, 1\}^{10}$, the hit phases $c_i \in \mathbb{Z}/t_i\mathbb{Z}$ (for $E_i = 1$) are independent and uniform. By convexity of $\Phi(A, B) = \sup_{j \ge 1} [2A/(j+1) - B/(j(j+1))]$, Jensen's inequality over the independent uniform phases $(c_i : E_i = 1)$ yields exact closed-form conditional moments that preserve the 4-slice CRT factorization of $L_{4S}$:

$$
\mathbb{E}_c[s_{(k_0, E, c)}] = s_{k_0} \prod_{i: E_i = 1} \frac{t_i - 1}{t_i}, \qquad
\mathbb{E}_c[Q_{(k_0, E, c)}] = \sum_{h \mid P_{\mathrm{base}}} \widetilde{B}_h^{(E)} S_{k_0, h},
$$
where $\widetilde{B}^{(E)} = \bigl(\prod_{i: E_i = 1} T_{t_i}\bigr) B^{\mathrm{eff},(L^*)}$ and $(T_t w)_h = \frac{t-2}{t} w_h + \frac{1}{t} \sum_{\operatorname{lcm}(g, t) = h} w_g$.

All singular-series weights $B_g^{\mathrm{eff},(L^*)}$ (all 1008 divisors $g \mid P_{\mathrm{base}}$) and the tail bound $\theta^{(L^*)} \le 4.10988 \times 10^{-5}$ ($X = 10^9$, $H = 1200$, $Y = 10^6$, $L_{\max} = 3 \cdot 10^6$) are computed independently from scratch for the 81-prime modulus $L^*$ (`calc_bg_theta.c`). The 9-group 4D weighted-variance kd-tree (depth 15, 32739 cells) is contracted with the exact 9889-state last group $G_1$ and all $2^{10} = 1024$ hit/miss events of $\mathcal{Q}$, then compressed along the 1D ratio $Q/s$ into 4096 strictly outward-rounded exact-integer cells (scale $10^{15}$) paired with 64 exact-integer cluster bins (`gen_c45a_lb_v2.c`).

## Verification

Run the standalone pure-stdlib zero-float Python 3 verifier:

```bash
python3 -W error verify_c45a_lb_v2.py
```

Verified properties:
- Runtime: ~1.1 s on Apple Silicon.
- AST self-audit: `0` float literals, `0` float references/calls, `0` banned imports, `0` `assert` statements.
- JSON strict parser: `0` floating-point literals in `certificate_c45a_lb_v2.json`.
- Independently verifies all 81 primes, exact orders, 10 slice groups, 21 clusters, 10 $\mathcal{Q}$ primes, exact multi-prime brute-force verification of the Phase-Averaged Multiplier Theorem, zero-float analytic tail $\delta$ at $X = 10^9$, moment consistency of `cop_bins` and `base_cells`, and exact outward-rounded integer evaluation over all $4096 \times 64 = 262{,}144$ pairs.
- Planted-error negative controls: `7/7` refused.

## Files and SHA-256 Checksums

| File | SHA-256 |
| --- | --- |
| `certificate_c45a_lb_v2.json` | `dd4277240f082457a17a40a891c63d6848a15d48f6c659dab1ed3a15aca6cd5d` |
| `verify_c45a_lb_v2.py` | `aed802d1aee726c6a5973b96c5ab48b18a1304ed68d7a672c0a960942e471479` |
| `gen_c45a_lb_v2.c` | `2a46c3467ed947978e8a4e6d3feb2302047e55450290b3706de09e488e02f0f3` |
| `calc_bg_theta.c` | `e88fc93f57fe2f79aad9715587c2c90a4a3a386750106663f72b078b579d096c` |
