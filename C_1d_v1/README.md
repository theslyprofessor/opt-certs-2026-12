# Improved Lower Bound for the Signed Third Autocorrelation Constant ($C_{1d}$)

## Result

$$
C_{1d} \;\ge\; M \;=\; \frac{100000000009}{75000000000}
\;=\; \frac{4}{3} + \frac{3}{25000000000}
\;=\; \frac{4}{3} + 1.2 \times 10^{-10}
\;=\; 1.3333333334533333\ldots
$$

- **Previous live world record (`[Kir2026b]`):** $\frac{1000000000081}{750000000000} = \frac{4}{3} + 1.08 \times 10^{-10} = 1.3333333334413333\ldots$
- **Strict improvement:** $+1.2 \times 10^{-11}$ (**$+11.11\%$** of the margin above $4/3$).
- **Scope:** Extends `[Tom2026]`'s published 2,048-part Proposition 6.12 nested-contour certificate (taking Tomar's published verification of all 2,048 parts sharing `kir_tomar_header.json` and `part_sha256` as input, identically to `[Kir2026b]` and `[Kaw2026-1d]`).

## Mathematical Improvements over `[Kir2026b]`

Two elementary, self-contained improvements sharpen the positive-quadrature mass-removal lemma of `[Kir2026b]` while keeping the exact same 256 primary boxes, 122 excluded primary arcs, 800 current boxes, and 1,600 older boxes:

### 1. Nonnegative-Quartic Sublevel Measure Lemma ($2\times$ sharper mass removal)

On each cell $I_k = [u_k, v_k]$ of width $h$, the optimal dual function $p \in \operatorname{span}(\Lambda)$ satisfies $r(t) = 1 - p(t) \ge 0$ everywhere on $I_k$, with four Hermite contact nodes $s_1 \le s_2 \le s_3 \le s_4$ in $I_k$ and interpolation residual

$$
r(t) = \frac{\prod_{j=1}^4 (t - s_j) \prod_{\lambda \in \Lambda} (-\lambda)}{24} \cdot \frac{D_5((s_1,\dots,s_4,t); (\Lambda, 0))}{D_4(s; \Lambda)}.
$$

Since $\Lambda = \{-2\pi i z_0, \overline{-2\pi i z_0}, -2\pi i z_1, \overline{-2\pi i z_1}\}$ is closed under complex conjugation, $\prod_{\lambda \in \Lambda} (-\lambda) = (2\pi |z_0|)^2 (2\pi |z_1|)^2 > 0$, and $D_4(s; \Lambda), D_5((s, t); (\Lambda, 0))$ are strictly positive reals whenever $c_4, c_5 > 0$. Consequently $P(t) := \prod_{j=1}^4 (t - s_j) \ge 0$ for all $t \in [u_k, v_k]$.

For any $t \in (u_k, v_k) \setminus \{s_1, s_2, s_3, s_4\}$, the sign of $P(t)$ is $(-1)^{\#\{j : s_j > t\}}$. Nonnegativity as $t \to v_k^-$, as $t \to u_k^+$, and across every interior node forces every distinct node in $\{s_1, s_2, s_3, s_4\}$ to have **even multiplicity**. Thus $P(t) = (t - \alpha)^2 (t - \beta)^2 = Q(t)^2$ for some $\alpha, \beta \in [u_k, v_k]$, where $Q(t) = (t - m)^2 - d^2$ with $m = (\alpha+\beta)/2$ and $d = |\beta-\alpha|/2$.

For any $u > 0$, setting $r = \sqrt{u}$:
- If $d^2 \le r$: $\{t \in \mathbb{R} : P(t) \le u\} = \{t : (t-m)^2 \le d^2 + r\}$ is one interval of length $2\sqrt{d^2 + r} \le 2\sqrt{2r} = (64 u)^{1/4}$.
- If $d^2 > r$: $\{t \in \mathbb{R} : P(t) \le u\} = \{t : d^2 - r \le (t-m)^2 \le d^2 + r\}$ is two intervals of total length
  $$2\left(\sqrt{d^2+r} - \sqrt{d^2-r}\right) = \frac{4r}{\sqrt{d^2+r} + \sqrt{d^2-r}} < \frac{4r}{\sqrt{2r}} = 2\sqrt{2r} = (64 u)^{1/4}.$$

With density cap $0 \le \omega' \le 2$, the mass of $\omega$ on $\{P \le u\}$ is at most $2(64u)^{1/4}$, so inverting $v = 2(64u)^{1/4} \iff u = v^4 / 1024$ gives

$$
\int_{I_k} P(t)\,d\omega(t) \;\ge\; \int_0^{m_k} \frac{v^4}{1024}\,dv \;=\; \frac{m_k^5}{5120},
$$

doubling `[Kir2026b]`'s bound $m_k^5 / 10240$.

### 2. Interior-Window Mass Removal on $[-a, a]$

For any rational $a \in (7/16, 1/2]$, because $\omega$ has density at most $2$ on $[-1/2, 1/2]$ and total mass $\beta = 1 - 1/M > 1/4$, the mass of $\omega$ outside $[-a, a]$ is at most $2(1 - 2a)$, so

$$
\omega([-a, a]) \;\ge\; \beta - 2(1 - 2a) \;>\; 4a - \frac{7}{4} \;=:\; \beta_{\mathrm{in}}(a) \;>\; 0.
$$

Partitioning only $[-a, a]$ into $K$ equal cells of width $h = 2a/K$ and leaving $\omega$ unchanged outside $[-a, a]$:
1. Total removable mass is at least $A \cdot \beta_{\mathrm{in}}(a)^5 / (5120 K^4)$ (with strictly smaller cell width $h = 2a/K$).
2. Every interlacing coordinate $b_5$ in the order-5 determinant ratio lies in $[-a, a]$, reducing the older-frequency error factor from $e^{\pi |\Im p'|}$ to $e^{2\pi a |\Im p'|}$:
   $$L(p') = \frac{e^{2\pi a |\Im p'|}}{c_5} \prod_{s \in \{z_0, z_1\}} \frac{|p' - s|\,|p' + \bar s|}{|s|^2}.$$

Using just three rational window widths $a \in \{12/25, 49/100, 1/2\}$ (196 pairs at $a = 12/25$, 348 at $a = 49/100$, 106,656 at $a = 1/2$) certifies all 107,200 surviving frequency-box pairs for $M = 100000000009 / 75000000000$.

## Files & Digests

- `transfer_v1.json.gz`: SHA-256 `502b86018f599f16b79afae86a2415dc449026d372f95e2f0d8c64bf6a605460`
- `kir_tomar_header.json`: SHA-256 `731167e8c8e8236e8fd611fb93341dce31c44076e3c89527c69e9c47940c6987`
- `verify_c1d_lb.py`: Self-contained zero-float, zero-assert Python standard-library verifier (`int` and `Fraction` only, fixed-point scale $10^{24}$).
- `generate_cert.py`: Search script that produced `transfer_v1.json.gz` (outside the trusted verification base).

## Verification

```bash
python3 -I /Users/ntiruviluamala/math-wave/C_1d_v1/verify_c1d_lb.py
```

Checks:
1. Header authentication against Tomar v13 (`variant="Cp"`, `tau=1/4`, `iv_eps=1e-6`, `T1=(21/20, 3/5, 3/5)`, 23 unique auxiliary ellipses).
2. Exact zero-float ellipse coverage of all 256 primary, 800 current, and 1,600 older boxes.
3. All 122 excluded primary arcs (976 sub-arcs, bisected to 1,952 micro-arcs) under density cap 2 and $\beta = 1 - 1/M$ using chord interpolation for $S(z)$ and piecewise-linear bathtub duality for $K_z(t)$.
4. All 107,200 surviving `(primary, current)` box pairs for $c_4 > 0$, $c_5 > 0$, mass removal $> \delta = 27/400000000036$, and $\delta L(p') < 10^{-6}$ over all 1,600 older boxes.
5. 8/8 planted-error negative controls (`NC1`–`NC8`), all strictly rejected.
