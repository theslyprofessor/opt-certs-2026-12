# C_13b v2 Upper Bound Record: Lebesgue's Convex Universal Cover

## Certified Result

$$C_{13b} < \frac{844081119339}{10^{12}} = 0.844081119339$$

- **Certified area enclosure**: `[0.84408111933822118207, 0.84408111933822118208]`
- **Verifier**: [verify_c13b_v2.py](file:///Users/ntiruviluamala/math-wave/records/C_13b_v2/verify_c13b_v2.py) (standalone Python 3 stdlib, zero floats, `0` AST float literals/calls, `0` `assert` statements, outward-rounded integer interval arithmetic at `SCALE = 10^55`, degree-24 Taylor models with rigorous remainder intervals)
- **Certificate**: [cert_c13b_v2.json](file:///Users/ntiruviluamala/math-wave/records/C_13b_v2/cert_c13b_v2.json)
- **Runtime**: `~1.13s` (`python3 -W error verify_c13b_v2.py`, exit code `0`, zero warnings)
- **Planted negative controls**: `9/9` strictly rejected

## Exact Comparison Against Prior Bounds

| Reference | Upper Bound | Strict Improvement by `C_13b_v2` |
| --- | --- | --- |
| `[Gu2026]` (Alex Gu) | `< 0.84408618768656634` | `> 5.06834e-6` (`0.00000506834...`) |
| `[NW2026-13bC]` (live record) | `< 0.844083153299407` | `> 2.03396e-6` (`0.00000203396...`) |
| Open PR #1073 (prior v1) | `< 0.844082344224` | `> 1.22488e-6` (`0.00000122488...`) |
| Open PR #1082 (`d3lefts`) | `< 0.844082245` | `> 1.12566e-6` (`0.00000112566...`) |
| **`C_13b_v2` (this record)** | **`< 0.844081119339`** | baseline |

## Mathematical Upgrade Over `[Gu2026]` / `[NW2026-13bC]` / PR #1073

The cover $\Omega$ uses the exact 4-parameter convex boundary family $\Omega(a, b_0, c_0, \delta)$ of Alex Gu (`[Gu2026]`, MIT license): straight segments, six unit-radius circular arcs, and the reflected algebraic curve $\Gamma(s)$ for $s \in [-1, 1]$. Sections 1, 3, 4, 5, and 6 of Gu's proof remain unchanged verbatim.

In Section 2 (the Chord Lemma), a constant-width-$1$ body $K$ is inscribed in the regular hexagon
$$H = \{z \in \mathbb{R}^2 : |z \cdot u| \le \tfrac{1}{2},\; |z \cdot v| \le \tfrac{1}{2},\; |z \cdot w| \le \tfrac{1}{2}\}$$
at an angle $\theta$ where $g_K(\theta) = 0$ and $g_K(\theta - \delta)\,g_K(\theta + \delta) \le 0$. Rotating the frame by $-\theta$, suppose $SK$ meets the top chord $RU$ (or its outer ray cone $\{t p : t \ge 1,\; p \in RU\}$) at $y$. Then:
1. $S(y) \in K \implies h_K(n_0) \ge S(y) \cdot n_0$.
2. $SK$ meets $v \cdot z = -\frac{1}{2}$ at $N(-b)$ and $w \cdot z = -\frac{1}{2}$ at $L(d)$ with $|y - N(-b)| \le 1$ and $|y - L(d)| \le 1$. Writing $P_b = U - N(-b_0)$ and $P_c = U - L(d_0)$ (unit vectors with $P_b \cdot j > 0$ and $P_c \cdot k > 0$), Cauchy-Schwarz immediately yields
   $$-b \ge -b_0 + G_b \cdot (y - U), \qquad d \ge d_0 + G_c \cdot (y - U),$$
   where $G_b = P_b / (P_b \cdot j)$ and $G_c = P_c / (P_c \cdot k)$. Reflecting across $v$ gives $N(b) \in K$ and $M(d) \in K$.
3. **Key upgrade (hexagon-face dual for $h_K(-n_2)$)**: In `[Gu2026]` (and PR #1073), $h_K(-n_2)$ was upper-bounded from the intersection of two unit disks $B(x, 1) \cap B(M(d), 1)$ via $-n_2 = \lambda A_0 + \mu H_0$. However, as $y$ moves away from $U$ along $RU$, the two-disk intersection protrudes outside the hexagon face $z \cdot (-w) \le \frac{1}{2}$, which artificially inflated $\mu$ and made the chord slope $m_2 \ge 0$ the binding bottleneck. Because $K \subset H$ already satisfies the exact support inequality $h_K(-w) \le \frac{1}{2}$, and $-n_2 = \mathrm{rot}(\delta, -w)$ lies strictly between $-w$ and the unit vector $H_0 = L(c_0) - M(d_0)$, we decompose
   $$-n_2 = \alpha (-w) + \mu H_0, \qquad \alpha > 0,\; \mu > 0,\; (H_0)_2 < 0.$$
   By sublinearity of $h_K$ and $\mathrm{diam}(K) \le 1$,
   $$h_K(-n_2) \le \frac{\alpha}{2} + \mu\bigl(1 + H_0 \cdot M(d)\bigr) \le \frac{\alpha}{2} + \mu\bigl(1 + H_0 \cdot M(d_0) + (H_0)_2 G_c \cdot (y - U)\bigr).$$

At $y = U$ ($d = d_0$), $L(c_0)$ satisfies both $L(c_0) \cdot (-w) = \frac{1}{2}$ and $L(c_0) = M(d_0) + H_0$, so this bound matches Gu's sharp value $(-n_2) \cdot L(c_0)$ at $y = U$ while cutting $\mu$ by ~40% and eliminating the $x$-dependence entirely. Combining all three inequalities gives the affine lower bound
$$g_K(\delta) = h_K(n_0) + h_K(-n_1) - h_K(-n_2) - \tfrac{1}{2} \ge m_0 + g_y \cdot (y - U),$$
where $g_y = S(n_0) + (\sin\delta) G_b - \mu (H_0)_2 G_c$. Certifying `val(U) > 0`, `val(R) > 0`, `gy . R > 0`, and `gy . U > 0` proves $g_K(\delta) > 0$ from $SK \cap RU \ne \emptyset$ alone. By reflection symmetry $S$, $K \cap RU \ne \emptyset$ implies $g_{SK}(\delta) = g_K(-\delta) > 0$, contradicting $g_K(-\delta)\,g_K(\delta) \le 0$.

No interior linearization parameter $\tau$ or auxiliary dual parameters $(t_A, t_H)$ are needed: the 4-parameter optimum sits cleanly in the interior of the `val(R) > 0` constraint (`val(R) > 2.73e-5`).

## Exact Rational Parameters

| Parameter | Exact Rational | Decimal |
| --- | --- | --- |
| `a` | `12531426 / 100000000` | `0.12531426` |
| `b0` | `3683328 / 100000000` | `0.03683328` |
| `c0` | `12569503 / 100000000` | `0.12569503` |
| `tan(delta/2)` | `4944907 / 100000000` | `0.04944907` |
| `claimed_upper_bound` | `844081119339 / 1000000000000` | `0.844081119339` |

## SHA-256 Checksums

- `verify_c13b_v2.py`: `7c6df31ef641a71a15ca32a07fadaa11def49ddd6d752dbf5bc954022aac3eba`
- `cert_c13b_v2.json`: `4f2700d465ff4be35be1b1c49ea310dc7d98bec4698d0d4fdac7abb1e4eb31ae`

## Reproduction

```bash
python3 -W error /Users/ntiruviluamala/math-wave/records/C_13b_v2/verify_c13b_v2.py
```

Checks verified:
- Upgraded `(-w, H0)` dual Chord Lemma (`alpha ~ 0.81851`, `mu ~ 0.20230`, `val(U) > 2.047e-8`, `val(R) > 2.738e-5`, `gy.R > 1.4167`, `gy.U > 1.4167`)
- Boundary convexity and cyclic normal ordering at all corners (`det(T - Q, nu(R, U)) > 1.916e-8`, `det(nu(R, U), g0) > 1.897e-5`)
- Sprague arc support projections, lower-left chord separation inequalities, top monotonicity, and exact dihedral symmetry preimage identities
- Degree-24 Taylor-Jet regularity, curvature (`det(Gamma', Gamma'') > 4.829e-7`), and branch checks on $\Gamma(s)$ over $[-1, 1]$
- Exact area sum `polygon + arcs + curve` enclosed in `[0.84408111933822118207, 0.84408111933822118208] < 0.844081119339`
- `9/9` planted negative controls strictly rejected (including `NC7`: reverting to Gu's `(A0, H0)` dual fails by `-3.56e-3`, confirming the `(-w, H0)` hexagon-face dual is essential)

## Attribution

Builds directly on the convex universal cover construction and zero-float interval framework of Alex Gu (`[Gu2026]`, `FireflySentinel/optimization-constants-llm-experiment @ c9a9682`, MIT license) and the four-parameter refinements of Devin Wright (`[NW2026-13bC]`).
