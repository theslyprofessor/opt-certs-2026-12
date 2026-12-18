# Certified 120-Digit Lower Bound for C_21c (de Bruijn-Newman Constant of the Davenport-Heilbronn Function)

## Record Result

In the heat-flow normalization $\partial_t H_t = -\partial_z^2 H_t$ with $s = (1 + iz)/2$ and $C_t(s) = e^{(t/4)\partial_s^2} C(s)$ (matching `constants/21c.md`):

- **New certified lower bound (v2, 120 exact decimal digits):**
  $$C_{21c} > 0.230607361896454609860659507485535027597918436770159633845891238585085722604652798531080245854305543741662285472855001218$$
  Exact rational:
  $$t_0 = \frac{230607361896454609860659507485535027597918436770159633845891238585085722604652798531080245854305543741662285472855001218}{10^{120}}$$
  In the $\tau = t/4$ convention:
  $$C_{21c}/4 > 0.0576518404741136524651648768713837568994796091925399084614728096462714306511631996327700614635763859354155713682137503045$$

## Exact Comparison vs Live `constants/21c.md` and Open PR #1095

| Source | Certified Digits | Lower Bound | Strict Gain of v2 |
| --- | ---: | --- | --- |
| Live `constants/21c.md` (Raymond 2026) | 30 | `0.230607361896454609860659507485` | `+5.3502759791843677015963384589123858508572...e-31` |
| Open PR #1095 (`C_21c/verify_c21c.py`) | 60 | `0.230607361896454609860659507485535027597918436770159633845891` | `+2.3858508572260465279853108024585430554374...e-61` |
| **This record (`C_21c_v2`)** | **120** | `0.230607361896454609860659507485535027597918436770159633845891238585085722604652798531080245854305543741662285472855001218` | **4x digits vs live, 2x digits vs PR #1095** |

Live upper bound from `constants/21c.md` (Raymond 2026): `< 0.230607361896454609860659507486`.

## Proof Method

Completely unconditional and self-contained (independent of any global zero-exclusion theorem):

1. **Fourier-cosine integral representation:**
   $$H_t(z) = \int_{-\infty}^{\infty} e^{t u^2} \Phi(u) \cos(z u) \, du, \qquad \Phi(u) = 4 e^{3u} \sum_{n=1}^{\infty} n a_n \exp\left(-\frac{\pi n^2}{5} e^{4u}\right),$$
   with 5-periodic $(a_n)$ given by $(a_0, a_1, a_2, a_3, a_4) = (0, 1, \kappa, -\kappa, -1)$ and $\kappa = (\sqrt{10 - 2\sqrt{5}} - 2)/(\sqrt{5} - 1) \in (0, 1)$.

2. **Zero-float outward-rounded interval evaluation:**
   `verify_c21c_v2.py` evaluates $H_{t_0}(z_0)$ and $H'_{t_0}(z_0)$ at
   $$z_0 = x_0 + i y_0 \approx 480.6902310425\dots + 5.3250761497\dots \times 10^{-61} i$$
   using 960-bit outward-rounded fixed-point integer interval arithmetic (pure Python 3 stdlib, 0 float literals, 0 `float` references, 0 `/` true-division operators, 0 `assert` statements).

3. **Machine-checked analytic error bounds:**
   Trapezoidal quadrature with step $h = 1/340$, cutoff $U = 7/4$ (596 nodes), and theta truncation $N_\theta = 30$ is padded outward by machine-checked bounds for:
   - theta-series truncation ($n > 30$),
   - tail truncation ($|u| > 7/4$) for both integral and trapezoidal sum,
   - Poisson summation discretization error in the analytic strip $|\operatorname{Im}(u)| \le 7/20 < \pi/8$.
   Total analytic error is certified to be $\le 1.48 \times 10^{-248}$.

4. **Shifted-contour second-derivative bound and Rouche's theorem:**
   Shifting the contour to $\mathbb{R} + i(7/20)$ certifies
   $$M_2 := \sup_{\zeta \in \overline{D}(z_0, r)} |H''_{t_0}(\zeta)| \le 10^{-69}.$$
   On the disk $\overline{D}(z_0, r)$ with $r = 10^{-75}$:
   - $0 < r < y_0$ ($r = 10^{-75} \ll 5.325 \times 10^{-61}$), so $\overline{D}(z_0, r) \subset \{\operatorname{Im}(z) > 0\}$ strictly;
   - $|H_{t_0}(z_0)| + \frac{1}{2} M_2 r^2 \le 5.00 \times 10^{-220} < 2.42 \times 10^{-216} \le |H'_{t_0}(z_0)| r$ (over $4840\times$ margin).
   By Rouche's theorem, $H_{t_0}$ has a unique (hence non-real) zero in $D(z_0, r)$. By Hurwitz's theorem and de Bruijn heat-flow monotonicity, $C_{21c} > t_0$ unconditionally.

## Reproduction & Verification

```bash
python3 -W error /Users/ntiruviluamala/math-wave/records/C_21c_v2/verify_c21c_v2.py
```

- Runtime: ~9.9s (Python 3 stdlib only, zero external dependencies).
- Warnings under `-W error`: 0.
- AST audit: 0 float literals, 0 `float` names, 0 `/` operators, 0 `assert` statements; imports limited to `math`, `sys`, `time`.
- Planted negative controls: 8/8 rejected (live UB, micro-step $t_0 + 10^{-120} > t^*$, real-axis disk $r = y_0$, perturbed $x_0$, perturbed $y_0$, oversized radius $r = 10^{-68}$, corrupted $\kappa$, inflated analytic error).

## Artifacts & SHA-256 Checksums

- `verify_c21c_v2.py`: `137dcf6628bb0066256e59cbc4a404704104fa5436edfd3d3faf37b80937c849`
- `certificate_c21c_v2.json`: `1a3ba4aa2da4d4309bff8d1f693778b34c18f03bca89bcd97aa4db16640f327d`
