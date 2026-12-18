# Certified 100-Digit Lower Bound for the Erdos Maximum-Term Constant $C_{51a}$ (Erdos Problem #513)

## Result

We certify the exact 100-digit rational lower bound

$$
C_{51a} \ge \frac{5850788196745135931824038724393763529047293498518380597609699394478025833748517738810673894597904641}{10^{100}}.
$$

This strictly improves both the live 30-digit recorded bound of [Tir2026-51a] ($585078819674513593182403872439 / 10^{30}$, adding 70 exact decimal digits and beating 60-digit precision by 40 digits) and a certified exact-rational upper bound on the actual witness function $f_{q_{\mathrm{Tir}}}$ of [Tir2026-51a]:

$$
B_{\mathrm{Tir,table}} < \beta(f_{q_{\mathrm{Tir}}}) < \frac{58507881967451359318240387243937635}{10^{35}} < B_{\mathrm{new}} \le \beta(f_{q_{\mathrm{new}}}),
$$

giving a genuine parameter improvement of $> 2.9047 \times 10^{-36}$ (and $\approx 3.8025 \times 10^{-36}$ over the true value $\beta(f_{q_{\mathrm{Tir}}}) \approx 0.58507881967451359318240387243937634910...$).

## Mathematical Derivation

1. **He-Tang Scaling Identity ([HT2026], Theorem 2.8).**
   For any complex parameter $q = \varepsilon / K$ with $0 < |q| < 1$ ($K = 1/|q| > 1$, $|\varepsilon| = 1$), the transcendental entire function $f_q(z) = \sum_{n=0}^{\infty} q^{n(n-1)/2} z^n$ satisfies
   $$
   \beta(f_q) = \liminf_{r \to \infty} \frac{\mu(r, f_q)}{M(r, f_q)} = \frac{1}{\max_{\theta \in \mathbb{R}} |P_q(\theta)|},
   \qquad
   P_q(\theta) = 2 \sum_{n=0}^{\infty} q^{T_n} \cos((2n+1)\theta),
   $$
   where $T_n = n(n+1)/2$.

2. **Witness Parameter.**
   We take the 102-digit exact rational complex parameter $q_{\mathrm{new}} = (q_x + i q_y) / 10^{102} \in \mathbb{Q}(i)$ near the two-peak KKT minimax optimum ($|P(0)| = |P(\theta^*)|$, $\nabla |P(0)| \parallel -\nabla |P(\theta^*)|$):
   - $q_x = -191205709389592268177815503992751263343034165604594893679036044541167701864242333806075074559771608717$
   - $q_y = -204897430980860118477991139905686974756317093077143351702857264099971579140902076242187779886208421129$

   Exact rational arithmetic verifies $0 < |q_{\mathrm{new}}|^2 \le r^2 < 1$ for $r = 281/1000$.

3. **Truncation, Certified Integer Power Rounding, and Chebyshev Reduction.**
   Truncating at $N = 19$ gives $T_{20} = 210$ and the exact geometric tail bound
   $$
   \tau_{19}(r) = \frac{2 r^{210}}{1 - r^{21}} < 4 \times 10^{-116}.
   $$
   For each $n = 1, \dots, 19$, we compute $p_n = q_{\mathrm{new}}^{T_n} = (A_n + i B_n) / D_q^{T_n}$ in exact integer arithmetic, round $p_n$ to a Gaussian rational $c_n = (C_{n,x} + i C_{n,y}) / D_c$ with $D_c = 10^{105}$, and certify
   $$
   (A_n D_c - C_{n,x} D_q^{T_n})^2 + (B_n D_c - C_{n,y} D_q^{T_n})^2 \le (D_q^{T_n})^2
   $$
   so that $|p_n - c_n| \le 1 / D_c$ for all $n = 1, \dots, 19$ ($p_0 = c_0 = 1$). By the triangle inequality,
   $$
   |P_{19}(\theta) - \tilde{P}_{19}(\theta)| \le 2 \sum_{n=1}^{19} |p_n - c_n| \le \frac{38}{10^{105}} =: \varepsilon_{\mathrm{round}}.
   $$
   Using $\cos((2n+1)\theta) = \cos(\theta) R_n(\cos^2 \theta)$, we form the degree-39 integer polynomial $Q_{\mathrm{int}}(x) = D_c^2 |\tilde{P}_{19}(\theta)|^2 \in \mathbb{Z}[x]$ on $x = \cos^2\theta \in [0, 1]$.

4. **Exact Integer Bernstein Certification.**
   With $M_0 = 17091714250676721912110694192895876609809738733185355201311519461640083423071153710653922971254335236 / 10^{100}$, exact integer Bernstein conversion (cross-checked at $x = 0, 1/2, 1$) and exact integer de Casteljau dyadic subdivision certify $\tilde{Q}_{19}(x) \le M_0^2$ on all of $[0, 1]$ using 163 leaves (max depth 162) that form a verified gap-free, overlap-free partition of $[0, 1]$.
   Exact rational multiplication verifies $B_{\mathrm{new}} \cdot (M_0 + \varepsilon_{\mathrm{round}} + \tau_{19}(r)) \le 1$.

5. **Investigation of Higher-Period / Multi-Parameter Scaling-Identity Generalizations.**
   We also tested whether any generalized scaling-identity bilateral Laurent series can break above the 2-parameter He-Tang supremum ($\beta^* \approx 0.58507881967451359318...$):
   - Higher-period scaling identities $k(\lambda z) = z^D k(z)$ for $D = 2, 3, 4$ (with $2D$ real parameters): local LP and second-order curvature checks around the embedded He-Tang optimum confirm $q^*$ is a strict local minimum (zero first-order descent directions, strictly positive second-order curvature $+3.4 \cdot \mathrm{step}^2$ along the $D=2$ null vector).
   - Lacunary / multi-step scaling patterns ($(2,1)$ in $D=3$, $(3,1)$ and $(2,1,1)$ in $D=4$, $(3,2)$, $(2,2,1)$, $(3,1,1)$ in $D=5$): all yield $\beta \le 0.5850788...$ (none beats $D=1$).
   - Anti-holomorphic scaling identities $\tilde{k}(\lambda z) = \mu_0 z^D k(z)$ ($D = 1, 2$): best found is $\beta \approx 0.5750003$ (beating Clunie-Hayman $4/7$, below He-Tang).

## Verification

Run the standalone pure-stdlib verifier:

```bash
python3 -W error verify_c51a_v2.py
```

- SHA-256 (`verify_c51a_v2.py`): `0c5699c316bdea6e7e646b94f3c700caa103aca40eff1f269d2d24ae3d81a4c6`
- AST self-audit: 0 float literals, 0 `float()` calls, 0 float module imports, 0 `assert` statements.
- Planted negative controls: 8/8 rejected.
- Runtime: ~0.12 seconds on standard Python 3.
