# Lower Bound on the Univalent Bloch Constant $C_{57c} \ge 613/1000 = 0.6130$

## Result

We prove the rigorous lower bound
$$
C_{57c} = B_u \ge \frac{613}{1000} = 0.6130.
$$
This improves the live lower bound in `teorth/optimizationproblems` (`constants/57c.md`, $1531/2500 = 0.6124^*$) by $+6/10000 = +0.0006$ (six times the gain of [Du2026-57c] and ten times the gain of [P2026]), with a compact $5.07\text{ MB}$ gzipped certificate verified from scratch in $\approx 7.0\text{ s}$ by a standalone pure-Python standard-library verifier using zero floating-point operations and zero `assert` statements.

Note on literature context: Frank Wikström's revised preprint arXiv:2610.34580v2 (Theorem 1.2(b), 5 Nov 2026) proves $C_{57c} \ge 0.619$ using Arb ball arithmetic over $10^7$ 2D polar cells (7 minutes on 4 cores of an M4 Pro). Our bundle provides an independent, self-contained, zero-float pure-Python certificate beating the live `constants/57c.md` bound (`0.6124*`) via a 1D boundary-circle simple-connectivity reduction and a 5D dyadic split tree.

## Mathematical Proof Structure

### 1. Landau Normalization and Exact Rational Stereographic Domain

Let $\mathcal{S}$ be the class of univalent holomorphic functions on $\mathbb{D}$ with $f(0) = 0, f'(0) = 1$, and let
$$
\mathcal{B} = \{f \in \mathcal{S} : (1 - |z|^2)|f'(z)| \le 1 \text{ for all } z \in \mathbb{D}\}.
$$
By Landau's normalization (Lemma 2.1 of [W2026], [Skin2009]), $B_u = \inf_{f \in \mathcal{B}} R_f$, where $R_f$ is the inradius of $f(\mathbb{D})$. Every $f \in \mathcal{B}$ satisfies $a_2 = 0$ and $|a_3| \le 1/3$. Using rotation $e^{-i\theta} f(e^{i\theta} z)$, complex conjugation $\overline{f(\bar{z})}$, and odd reflection $-f(-z)$ (all preserving $\mathcal{B}$ and $R_f$), we may assume
$$
f(z) = z - s z^3 + a z^4 + a_5 z^5 + a_6 z^6 + \cdots, \qquad s \in [0, 1/3], \quad \operatorname{Re} a \ge 0, \quad \operatorname{Im} a \ge 0.
$$
By the $2 \times 2$ Grunsky inequality applied to $f$ (Lemma 3.1 of [W2026]), $|a| \le b(s) := \frac{2}{3} - \frac{s^2}{2}$. We parameterize this feasible set exactly without trigonometric functions via the rational stereographic cube
$$
(s, x_1, t) \in \Omega := \left[0, \frac{1}{3}\right] \times [0, 1] \times [0, 1], \qquad a(s, x_1, t) = \left(\frac{2}{3} - \frac{s^2}{2}\right) x_1 \frac{1 - t^2 + 2 i t}{1 + t^2}.
$$
With $\varphi(\zeta) = 1/f(1/\zeta) = \zeta + s\zeta^{-1} - a\zeta^{-2} + \beta_3\zeta^{-3} + \beta_4\zeta^{-4} + \cdots$ ($\beta_3 = s^2 - a_5$, $\beta_4 = -a_6 - 2sa$), Lemma 7.1 of [W2026] gives
$$
|\beta_3| \le \frac{2}{\sqrt{15}} + \frac{1}{36} < \frac{9}{16}, \qquad |\beta_4| \le \frac{2}{5} + \frac{2}{9} < \frac{5}{8},
$$
both re-verified in exact `Fraction` arithmetic by the verifier. Thus $(\beta_3, \beta_4) \in \Pi_0 := [-9/16, 9/16]^2 \times [-5/8, 5/8]^2$.

### 2. Simple Connectivity Reduction (1D Boundary Circle Criterion)

Because $f \in \mathcal{B}$ is univalent on $\mathbb{D}$, its image $f(\mathbb{D})$ is simply connected. If an open disk $D(c, R)$ has $\partial D(c, R) \subset f(\mathbb{D})$, then for any $w_0 \in D(c, R)$, assuming $w_0 \notin f(\mathbb{D})$ would make $(z - w_0)^{-1}$ holomorphic on $f(\mathbb{D})$, contradicting $\frac{1}{2\pi i}\oint_{\partial D(c, R)} (z - w_0)^{-1}\,dz = 1$ by Cauchy's theorem. Therefore:
$$
\partial D(c, R) \cap (\mathbb{C} \setminus f(\mathbb{D})) = \emptyset \implies D(c, R) \subset f(\mathbb{D}) \implies R_f \ge R.
$$
This replaces 2D polar-cell coverings of $\overline{D}(c, R)$ with 1D coverings of $\partial D(c, R)$, parameterized exactly by four rational stereographic quarter-circles
$$
w_q(\tau) = c + R \cdot i^q \cdot \frac{1 - \tau^2 + 2 i \tau}{1 + \tau^2}, \qquad q \in \{0, 1, 2, 3\}, \quad \tau \in [0, 1].
$$
Furthermore, every omitted value $w \notin f(\mathbb{D})$ satisfies $|w| > 1/2$, since the first row of the $2 \times 2$ Grunsky contraction $M_{s,a}(w)$ has squared norm $\frac{1}{4|w|^2} + 3|\frac{s}{2} - \frac{1}{8w^2}|^2 \le 1$, which fails for $|w| \le 1/2$ and $s \le 1/3$ (giving $\ge 1 + 3(1/3)^2 = 4/3 > 1$).

On any arc $\tau \in [\tau_0, \tau_1]$ with midpoint $\tau_m = (\tau_0 + \tau_1)/2$, $e_m = e_q(\tau_m)$, $w_m = c + R e_m$, and chord bound $\delta = R \max(|e_q(\tau_0) - e_m|, |e_q(\tau_1) - e_m|)$, every point $w = w_m + \Delta$ on the arc satisfies the exact circular decomposition $\Delta = \alpha T + \gamma e_m$ with unit tangent $T = i e_m$, $|\alpha| \le \delta$, and sagitta $|\gamma| \le \delta^2 / (2 R)$. For any Laurent polynomial $F(w) = \sum_{k=1}^d c_k w^{-k}$ and $r_{\min} = |w_m| - \delta > 0$, Taylor's theorem with integral remainder yields
$$
\operatorname{Re} F(w) \le \operatorname{Re} F(w_m) + |\operatorname{Re}(F'(w_m) T)|\,\delta + |F'(w_m)|\,\frac{\delta^2}{2 R} + \frac{\delta^2}{2}\sum_{k=1}^d k(k+1)|c_k|\,r_{\min}^{-(k+2)}.
$$

### 3. Rationalized Grunsky and Bloch Witness Forms

All irrational square-root entries ($\sqrt{2}, \sqrt{3}, \sqrt{5}, \sqrt{15}$) in the Grunsky matrices $M_{s,a}(w)$, $G_{1/w}$, $G_0$, and $E$ are eliminated by diagonal rescaling of the witness vectors:

1. **Type 1 ($2 \times 2$ Grunsky on $\partial D(c, R)$)**: For $\tilde{z} = (\tilde{z}_1, \tilde{z}_2) \in \mathbb{Q}[i]^2$ representing $z = (\sqrt{3}\tilde{z}_1, \tilde{z}_2)$, every omitted value $w$ satisfies $3|\tilde{z}_1|^2 + |\tilde{z}_2|^2 + \operatorname{Re}(3\tilde{z}_1\tilde{z}_2 s - \frac{3}{2}\tilde{z}_2^2 a - \frac{3}{2}\tilde{z}_1^2 w^{-1} - \frac{3}{4}\tilde{z}_1\tilde{z}_2 w^{-2} - \frac{1}{8}\tilde{z}_2^2 w^{-3}) \ge 0$. Certifying strict negativity over a box $Q$ and all arcs covering $\partial D(c, R)$ proves $D(c, R) \subset f(\mathbb{D})$.
2. **Type 2 (Exclusion certificate `(G_0), (E), (P)`)**: A positive rational combination of inequalities from the rationalized $3 \times 3$ contraction $G_0$, the rationalized $2 \times 2$ even Grunsky contraction $E$, and the pointwise Bloch inequality (Lemma 7.2 of [W2026]): for $\zeta \in \mathbb{Q}[i]$ with $|\zeta| < 1$ and $|\nu|^2 \le \mu^2$,
   $$
   \mu\, C_{\mathrm{up}}(|\zeta|) - \operatorname{Re}\!\left(\bar{\nu}\bigl(1 - 3 s \zeta^2 + 4 a \zeta^3 + 5(s^2 - \beta_3)\zeta^4 - 6(\beta_4 + 2 s a)\zeta^5\bigr)\right) \ge 0,
   $$
   where $C_{\mathrm{up}}(r) = \frac{1}{1-r^2} + \frac{256}{27}r^6 + \frac{e_{\mathrm{up}}}{2}\frac{r^7(9 - 8r)}{(1-r)^2}$ with $e < e_{\mathrm{up}} = 2718281829/10^9$ (proved in exact `Fraction` arithmetic from the 14-term factorial series). Certifying strict negativity of the maximum over $Q \times \Pi$ proves no $f \in \mathcal{B}$ exists in $Q \times \Pi$.
3. **Type 3 ($3 \times 3$ Grunsky `(G_{1/w}), (G_0), (E), (P)` on $\partial D(c, R)$)**: Same dual linear combination including $G_{1/w}$ (with $d = 5$ Laurent terms and exact midpoint $s$-perturbation bounds) on each arc of $\partial D(c, R)$.

### 4. Exact 5D Dyadic Split Tree Coverage

The certificate `c57c_lb_v2_cert.json.gz` encodes a complete binary split tree over the 5D root box
$$
\Omega \times \left[-\frac{9}{16}, \frac{9}{16}\right]^2 = \left[0, \frac{1}{3}\right] \times [0, 1] \times [0, 1] \times \left[-\frac{9}{16}, \frac{9}{16}\right]^2.
$$
Each internal node `[0, axis, left, right]` bisects the current box along `axis` in $\{s, x_1, t, \operatorname{Re}\beta_3, \operatorname{Im}\beta_3\}$, guaranteeing exact coverage with zero gaps by structural induction. Every leaf is certified as Type 1 (`376` leaves, `17,619` arcs), Type 2 (`74` leaves), or Type 3 (`1,092` leaves, `97,491` arcs).

## Verification

Run the standalone pure-Python standard-library verifier (zero floats, zero `assert` statements, outward-rounded integer arithmetic at scale $2^{60}$):

```bash
python3 -W error verify_c57c_lb_v2.py
```

### Verification Receipt

- Target bound: $C_{57c} = B_u \ge 613/1000 = 0.6130$
- Certificate file: `c57c_lb_v2_cert.json.gz` (`5,066,709` bytes)
- SHA-256: `e7d6331757c9bc2940d5104002142727ba14038c9b77c66c430fd66ef3f6fd3b`
- Leaves: `T1=376`, `T2=74`, `T3=1092` (`1,542` total leaves)
- Arcs: `A1=17619`, `A3=97491` (`115,110` total arcs)
- Negative controls: `7/7` planted-error mutations rejected
- Runtime: `~7.0 s`
