# Tight Alternating Knot Constant `C_22b`: Upper Bound `C_22b <= 69828 / 10000 = 6.9828`

## Main Theorem

Let $C_{22b}$ denote the tight alternating knot constant (entry `22b` of Terence Tao's `teorth/optimizationproblems` catalog), defined as the largest constant $b_o$ such that
$$
R(K) \ge b_o \, \operatorname{cr}(K)
$$
for every nontrivial alternating knot or link $K$, where $R(K) = \inf_{\gamma \in K} \operatorname{Len}(\gamma)/\Delta(\gamma)$ is the ropelength in the unit tube-radius (circumradius) convention of Cantarella, Kusner, and Sullivan (2002) and $\operatorname{cr}(K)$ is the minimal crossing number.

**Theorem.** For every integer $n \ge 1$, there exists an explicit $C^{1,1}$ simple closed curve $\Gamma_n \subset \mathbb{R}^3$ of thickness $\Delta(\Gamma_n) \ge 1$, ambient isotopic in $\mathbb{R}^3$ to the alternating torus knot $T(2, 72n + 1)$, with contour length
$$
\operatorname{Len}(\Gamma_n) \le \frac{69828}{10000}\,(72n + 1) + 100.
$$
Since $T(2, 72n + 1)$ admits a reduced alternating diagram with $72n + 1$ crossings (the closure of the two-strand braid $\sigma_1^{72n+1}$), Murasugi's theorem (1987) gives $\operatorname{cr}(T(2, 72n + 1)) = 72n + 1$. Letting $n \to \infty$ yields the limiting upper bound
$$
C_{22b} \le \frac{69828}{10000} = 6.9828.
$$

This improves the prior live catalog upper bound `< 7.06712445*` ([NW2026-22b], tightening [Du2026-22b]'s `7.06780*`) by more than `0.08432` (a `1.19%` reduction) and is the first certified upper bound on $C_{22b}$ below `7.0`.

## Structural Innovation

Every prior modulated four-strand superhelix upper bound on `C_22b` ([Huh2018], [Pinho2026], [SCIEL2026], [Pinho2026b], [SCIEL2026b], [Du2026-22b], [NW2026-22b]) imposed two unnecessary geometric restrictions:

1. **Unshifted $180^\circ$ symmetry ($\phi = 0$).** The second double helix $\mathrm{DH}_2$ was placed as a pure $180^\circ$ rotation of $\mathrm{DH}_1$ around the $z$-axis with zero vertical shift ($\Delta z = 0$). Consequently, the two outer strands met head-on at $u = 0, z = 0$, pinning the superhelix centerline radius to $R \gtrsim 2.95$.
2. **Outer-strand vertical monotonicity ($v_{z,\mathrm{out}}(u) > 0$).** Requiring the outer strand's lab-frame $z$-coordinate to be strictly increasing forced the twist ratio $N$ to remain above $N \gtrsim 39.35$ (e.g., $N = 1220/31$ in [Du2026-22b]), preventing tighter superhelical coiling.

We remove both bottlenecks simultaneously:

1. **Half-pitch screw interleaving ($\phi = \pi$).** We define $\mathrm{DH}_2$ as the image of $\mathrm{DH}_1$ under the exact rigid screw isometry
   $$
   S_\pi(x, y, z) = \operatorname{Rot}_z^{\mathrm{cw}}\!\left(\pi + \frac{\pi}{N}\right)(x, y, z) + \left(0, 0, \lambda h \frac{\pi}{N}\right).
   $$
   At every height $z$, $\mathrm{DH}_2$'s centerline remains diametrically opposite $\mathrm{DH}_1$'s centerline, while its modulation phase is shifted by $\pi$ (half a pitch). The two outer strands interleave like zipper teeth along the central axis, allowing $R$ to drop to $R \approx 2.8508$ while maintaining strict pairwise distance $\ge 2$.
2. **Global unwinding without outer $z$-monotonicity ($N = 18$).** Because the superhelix centerline is tilted by $\arctan(R/h) \approx 26.6^\circ$, the outer strand's lab-frame $z$-velocity dips slightly negative on its inward arc even though it winds monotonically around the inner core and stays strictly separated in the unwound half-space. Using integer $N = 18$ (one superhelix turn per block, family $T(2, 72n + 1)$) with only $K = 6$ Fourier harmonics achieves a certified per-crossing length below `6.9827232 < 6.9828`.

## Explicit Curve Parameterization

All parameters are stored as exact integers in `cert_c22b_v2.json` with common denominator $D = 10^9$:
- Integer twist ratio $N = 18$, screw phase $\phi = \pi$,
- Superhelix radius $R = 2850844628 / 10^9$, pitch parameter $b = 334194502 / 10^9$, global scale $\lambda = 997700000 / 10^9$,
- Derived constants $h = (N - 1)b = 17b$, $s = \sqrt{R^2 + h^2}$, $h_s = h/s$, $R_s = R/s$, $t(u) = u/N$.

For each strand $\alpha \in \{\mathrm{out}, \mathrm{in}\}$ of $\mathrm{DH}_1$, define the $K = 6$ Fourier profiles
$$
f_A(u) = a_0 + \sum_{k=1}^6 a_k \cos(ku), \qquad
f_B(u) = \sum_{k=1}^6 b_k \sin(ku), \qquad
f_T(u) = \sum_{k=1}^6 t_k \sin(ku),
$$
and set $\rho(u) = R - f_A(u)$, $\tau(u) = h_s f_B(u) - R_s f_T(u)$. Then $\mathrm{DH}_1$'s strand $\gamma_{1,\alpha}(u)$ is
$$
\gamma_{1,\alpha}(u) = \lambda \begin{pmatrix}
\rho(u)\cos t + \tau(u)\sin t \\
-\rho(u)\sin t + \tau(u)\cos t \\
h t + R_s f_B(u) + h_s f_T(u)
\end{pmatrix}, \qquad u \in [\pi, \pi + 36\pi n],
$$
and $\mathrm{DH}_2$'s strand is $\gamma_{2,\alpha}(u) = S_\pi(\gamma_{1,\alpha}(u))$.

Because $N = 18$ is an integer, the endpoints at $u_0 = \pi$ and $u_1 = \pi + 36\pi n$ have identical $(x, y)$ coordinates and identical unit tangents (with $T_z > 0.63 > 0$ on all four strands), shifted vertically by $n \cdot 18 \cdot (2\pi \lambda h / N)$.

## Explicit $C^{1,1}$ Cap Closure and Knot Type

At both $u_0 = \pi$ (bottom) and $u_1 = \pi + 36\pi n$ (top), each of the four body strands is smoothly ($C^1$) turned to vertical $(0, 0, \pm 1)$ by a planar circular fillet of radius $r_f = 21/20 = 1.05 > 1$ (curvature $20/21 < 1$).

- **Top cap (parallel pairing):** Vertical risers extend the outer pair ($\mathrm{DH}_1\text{-out}, \mathrm{DH}_2\text{-out}$) to $Z_{\mathrm{top,out}}$ and the inner pair ($\mathrm{DH}_1\text{-in}, \mathrm{DH}_2\text{-in}$) to $Z_{\mathrm{top,in}} = Z_{\mathrm{top,out}} - 3/2$, closed by two nested vertical semicircular arches of radii $> 2.75$.
- **Bottom cap (radius-swap pairing):** To connect the four strands into a single knot, $\mathrm{DH}_2\text{-out}$ joins $\mathrm{DH}_1\text{-in}$ and $\mathrm{DH}_2\text{-in}$ joins $\mathrm{DH}_1\text{-out}$. Each bottom riser executes a $C^{1,1}$ double quarter-circle S-bend of radius $r_{\mathrm{turn}} = 13/10 = 1.3 > 1$ in opposite horizontal directions $\pm \hat{u}_\perp$ perpendicular to the endpoint axis, placing the two bottom semicircular arches (radii $> 3.7$) in parallel vertical planes separated by $4 r_{\mathrm{turn}} = 5.2 > 2$.

The certified total length of both caps combined is at most `93.6864 <= 100`, independent of $n$.

### Thickness Reduction

By the global thickness theorem of Cantarella, Kusner, and Sullivan (2002) (and Schur's chord-arc inequality), a $C^{1,1}$ closed curve $\Gamma$ satisfies $\Delta(\Gamma) \ge 1$ whenever:
1. Its curvature satisfies $\kappa \le 1$ almost everywhere, and
2. Every pair of points on $\Gamma$ at intrinsic arc-length distance $\ge \pi$ has Euclidean distance $\ge 2$.

The verifier certifies (1) on all body strands ($\max \kappa^2 \le 0.9567 < 1$) and cap arcs ($\kappa \le 20/21 < 1$), and certifies (2) across all body-body pairs (analytic far-turn $z$-bound for $|k| \ge 3$ and $k \le -4$, plus exact Taylor-2 adaptive 2D subdivision on the finite window), all cap-cap pairs, and all cap-body pairs.

### Ambient Isotopy to $T(2, 72n + 1)$

Apply the global $C^\infty$ unwinding diffeomorphism $\Psi : \mathbb{R}^3 \to \mathbb{R}^3$,
$$
\Psi(x, y, z) = \left(x\cos\!\left(\frac{z}{\lambda h}\right) - y\sin\!\left(\frac{z}{\lambda h}\right),\; x\sin\!\left(\frac{z}{\lambda h}\right) + y\cos\!\left(\frac{z}{\lambda h}\right),\; z\right).
$$
The verifier certifies that for all $u \in [0, 2\pi]$:
- $\Psi_x(\gamma_{1,\mathrm{out}}(u)) \ge 0.8804 > 4/5 > 0$ and $\Psi_x(\gamma_{1,\mathrm{in}}(u)) \ge 2.7503 > 2 > 0$. By exact screw symmetry, $\Psi(\mathrm{DH}_2)$ lies strictly in $\{x' \le -0.8804 < 0\}$, so $\Psi(\mathrm{DH}_1)$ and $\Psi(\mathrm{DH}_2)$ are strictly separated by the plane $x' = 0$.
- The inner core is strictly vertically monotone ($v_{z,\mathrm{in}}(u) \ge 0.2415 > 0$), and in unwound coordinates the outer strand maintains horizontal clearance $\ge 1$ from the inner core while executing $18n$ positive full turns in each half-space.

Thus in the unwound frame, $\Psi(\mathrm{DH}_1)$ and $\Psi(\mathrm{DH}_2)$ form two unlinked straight double helices of $18n$ full turns each ($36n$ crossings each, $72n$ crossings total), joined in parallel at the top and with one radius-swap crossing at the bottom, yielding an ambient isotopy to $T(2, 72n + 1)$. Independently, direct computation of the Polyak-Viro second Vassiliev invariant on the $n = 1$ curve yields $v_2 = 666 = (73^2 - 1)/8$, matching $T(2, 73)$.

## Verification

Run the standalone zero-float exact integer interval verifier (pure Python stdlib only, zero float literals or `float()` calls, zero `assert` statements):

```bash
python3 -W error verify_c22b_v2.py
```

Expected output (runtime ~14s):
- `[PASS]` Curvature $\max \kappa^2 \le 0.9566956 < 1.0$
- `[PASS]` Body separation $\min d^2 \ge 4.0000000$
- `[PASS]` Unwound half-space separation $\Psi_x(\mathrm{DH}_1) \ge 0.8804322 > 0$
- `[PASS]` Inner vertical monotonicity $\min v_z \ge 0.2415845 > 0$
- `[PASS]` Explicit $C^{1,1}$ caps certified ($\text{cap\_len} \le 93.6864 \le 100$)
- `[PASS]` Per-crossing length $\le 6.9827232 \le 69828/10000 = 6.9828$
- `7/7` planted-error negative controls (`NC1`..`NC7`) rejected.
