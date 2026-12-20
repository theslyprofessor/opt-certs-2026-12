# C_42a (Turan's Pure Power Sum Constant / Erdos Problem #519) Lower Bound v3

## Result

Uniform lower bound for all positive integers $n \ge 1$:

$$R_n \ge \frac{5043}{10000} = 0.5043, \qquad C_{42} \ge \frac{5043}{10000} = 0.5043.$$

- Strict gain over live `constants/42a.md` record (`0.50391*`, `[NW2026-42aJ]`): `+0.00039` (`39x` larger than `[NW2026-42aJ]`'s `+0.00001` step; `+9.97%` in margin above `1/2`).
- Strict gain over `[Tir2026-42a-v2]` (`0.5039*`): `+0.00040` (`+10.26%` in margin above `1/2`).

## Structural Analytic Tightenings over v2 (`0.5039`)

Building on the Biro first-escape framework (`r = 1/sqrt(2)`, `c = 9652/10000`, harmonic `alpha = 5/8`, `lambda = 41/500`, exact Abel summation in `Q0`, index-shift `V1 = V1m + k A (s - v)`, defect bound `theta >= max(1/k, t / (2((1-r)(s+q)+t)))`, and shifted monotone variance SOS at `c = 5/9`), v3 adds two structural coupling theorems that directly attack the dominant Disk 2 radius `r2 = sqrt((1 - h^2)(q^2 - |w0|^2))` and its coupling to the second moment `M2`:

1. **Exact 3-Term SOS Telescoping Lower Bound on `h = |U_k| / V_k`**:
   Let $E_m := V_m - \|U_m\| \ge 0$ ($E_1 = 0$), $h_m := \|U_m\| / V_m \in [c, 1]$, and $R_m := m X_m / V_m$ for $1 \le m \le k - 1$. From $\|U_{m+1}\| > \|U_m\|$ and Newton identity `N2` ($\|2 U_m - m C_m\|^2 \le q^2 V_m^2$),
   $$E_{m+1} - E_m = \frac{2\|U_m\| X_m (1 - \cos\phi_m)}{\|U_m\| + X_m + \|U_{m+1}\|} \le X_m (1 - \cos\phi_m) \le \frac{V_m}{4 m} \cdot \frac{q^2 - (2 h_m - R_m)^2}{h_m}.$$
   For every $B_0 \in (0, 8)$, every $h_m \in [c, 1]$, and every $R_m \in \mathbb{R}$, the exact 3-term nonnegative decomposition
   $$\frac{q^2}{c} - \left(2 B_0 - \frac{B_0^2}{4}\right) c + B_0 R_m - \frac{q^2 - (2 h_m - R_m)^2}{h_m} = q^2\left(\frac{1}{c} - \frac{1}{h_m}\right) + \left(2 B_0 - \frac{B_0^2}{4}\right)(h_m - c) + \frac{1}{h_m}\left(R_m - 2 h_m + \frac{B_0 h_m}{2}\right)^2 \ge 0$$
   with $R_m V_m / m = X_m$ yields $E_k \le A(B_0) \sum_{m=1}^{k-1} (V_m / m) + (B_0 / 4)(V_k - 1)$, where $A(B_0) = \frac{1}{4}(q^2/c - (2 B_0 - B_0^2/4) c)$.
   Combining with the exact Abel identity
   $$(1 + r \gamma_M) \sum_{m=1}^{k-1} \frac{V_m}{m} = (V_k - 1) - r \sum_{j=1}^{k-1} (H_{j, k-1} - 1)(j a_j - \gamma_M X_{j-1}) - \sum_{j=1}^{k-1} j H_{j, k-1} (\delta_j - \delta_{j-1})$$
   (where $H_{j, k-1} = \sum_{l=j}^{k-1} 1/l$), the exact harmonic variance identity for all $k \ge 2, 1 \le m \le k - 1$,
   $$\sum_{j=m}^{k-1} (H_{j, k-1} - 1)^2 = (k - m) - (m - 1) H_{m, k-1}^2 - H_{m, k-1} < k - m,$$
   and $j H_{j, k-1} \le k (37/100 + 1/k)$, yields
   $$1 - h \le \max(0, c_V) + |c_{RD}| \frac{r \sqrt{v_M \cdot \mathrm{remNum}}}{v} + \max(0, c_{RD}) \left(\frac{37}{100} + \frac{1}{k}\right)\frac{t}{v},$$
   where $c_V = A(B_0)/(1 + r \gamma_M) + B_0/4$ and $c_{RD} = -A(B_0)/(1 + r \gamma_M)$. At the bottleneck, this lifts $h$ from $c = 0.9652$ to $h \ge 0.9680+$, shrinking $1 - h^2$ by ~8%.

2. **Exact Coupled `(h, M2)` Second-Moment Bound at `(c, lambda) = (11/20, 1/4)`**:
   The harmonic weight $H_{j, k-1} - 1$ in the `h` bound and the linear weight $j/k - c$ in `M2 - gamma_M V1m` are strongly anti-correlated (`rho ~ -0.866`) against the same radial residual $g_j = j a_j - \gamma_M X_{j-1}$. Adding $\lambda = 1/4$ times the `h` inequality (for $B_0 \in \{48/100, 58/100, 68/100\}$ with $c_{RD} > 0$) to `M2 - gamma_M V1m` gives
   $$\frac{M_2 - \gamma_M V_{1m}}{k^2 A} \le \sqrt{\frac{1}{25} v_M \cdot \mathrm{remNum}} + \frac{1}{4} \cdot \frac{\max(0, c_V) + c_{RD}(37/100 + 1/k)(t/v) - (1 - h)}{c_{RD} r} \cdot v,$$
   using the exact finite-$k$ inequality
   $$\sum_{j=m}^{k-1} \left(\left(\frac{j}{k} - \frac{11}{20}\right) + \frac{1}{4}(H_{j, k-1} - 1)\right)^2 < \frac{1}{25}(k - m) \qquad \forall k \ge 2,\ 1 \le m \le k - 1,$$
   proved by exact integer SOS (`G2a`) and Positivstellensatz (`G2b`) bivariate polynomial identities verified inside `verify_c42a_v3.py`. This removes the `s` variance term completely and reduces the `m2` variance factor by ~2.3x.

## Files

- `verify_c42a_v3.py`: Standalone pure-Python 3 stdlib zero-float verifier (`SC = 2^40` exact integer directed interval arithmetic, AST audit certifying `0` floats, `0` banned imports, `0` true divisions `/`, `0` asserts, and `10/10` planted negative controls rejected).
  - SHA-256: `ba58e0fa4240c82b2ff541d8483b611d0f8dd910c235751161e8a0d0b418fd11`
- `cert_5043_10000.txt.gz`: Compressed 23-slab adaptive-8D preorder binary split tree certificate (`3,379,950` leaves covering `t in [0, 6082/10^6]`).
  - Gzipped SHA-256: `dbae746b704a58a98ae28650a5709707fad960f0e8b8293478cba5051655bd41`
  - Raw SHA-256: `41c7c03767dd1e8f4f1b9bfdddddac733bd53a3dd43420931054ecbcbb379e2f`
- `cert_c42a_v3.json`: Structured certificate metadata (exact rational parameters, slab headers, leaf counts, SHA-256 checksums).
  - SHA-256: `fde2725d994d002fd642821ca73c6d8bb86bf3b48f847659666b4f803fc72c09`
- `gen_c42a_v3.c`: Multithreaded C generator used to build `cert_5043_10000.txt.gz`.

## Verification

```bash
python3 -O -I -B -W error verify_c42a_v3.py
```
