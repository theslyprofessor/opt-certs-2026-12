# A Certified Lower Bound $L \ge 523/1000 = 0.5230$ for Landau's Constant ($C_{57b}$)

## 1. Abstract and Main Theorem

Let $\mathcal{F}$ denote the class of all holomorphic functions $f : \mathbb{D} \to \mathbb{C}$ on the open unit disk $\mathbb{D} = \{z \in \mathbb{C} : |z| < 1\}$ normalized by $f'(0) = 1$. For each $f \in \mathcal{F}$, let $L_f$ be the supremum of radii $\rho > 0$ such that the image $f(\mathbb{D})$ contains an open Euclidean disk of radius $\rho$. **Landau's constant** (Problem $C_{57b}$ in the `teorth/optimizationproblems` catalog) is defined by

$$L := \inf_{f \in \mathcal{F}} L_f.$$

Rademacher's long-standing conjecture (1943) asserts that $L = \Gamma(1/3)\Gamma(5/6)/\Gamma(1/6) \approx 0.5432589653$, attained by the universal cover of the complement of a regular triangular lattice.

**Theorem 1 (Main Result).** *Landau's constant satisfies the exact rational lower bound*

$$L \ge \frac{523}{1000} = 0.5230.$$

Equivalently, every hyperbolic domain $\Omega \subset \mathbb{C}$ containing $0$ whose curvature-$(-1)$ hyperbolic density $\rho_\Omega$ achieves its global minimum $\rho_\Omega(0) = 1$ at the origin has Euclidean inradius at least

$$R := \frac{523}{500} = 1.0460.$$

The inequality $L \ge 523/1000$ is non-strict because it passes through the exhaustion limit $s_0 \uparrow 1$ on $f(s_0 \mathbb{D})$ (Section 3.1). This strictly improves the prior live record $L \ge 261/500 = 0.5220$ (`[NW2026-57b]`) by $+0.0010$, and improves `[Kaw2026-57b]` ($0.5210$) by $+0.0020$, while requiring **41% fewer leaves** (`720` leaves versus `1,220` in `[NW2026-57b]`), a **144.2 KiB (147,684-byte)** rational certificate ([cert_c57b_v2.json](file:///home/ntiruviluamala/math-wave/records/C_57b_v2/cert_c57b_v2.json)), and **under 20 seconds** of single-threaded, zero-float, pure Python standard-library verification ([verify_c57b_v2.py](file:///home/ntiruviluamala/math-wave/records/C_57b_v2/verify_c57b_v2.py)).

---

## 2. Context and Comparison of Bounds on $C_{57b}$

| Reference | Bound on $L$ | Normalized $R = 2L$ | Leaf Count | Cert Size | Method / Status |
| :--- | :---: | :---: | :---: | :---: | :--- |
| `[Ahl1938]` | $L \ge 1/2 = 0.5000$ | $1.0000$ | N/A | N/A | Ahlfors ultrahyperbolic method |
| `[Yan1995]` | $L > 1/2 + 10^{-335}$ | $> 1 + 2\cdot 10^{-335}$ | N/A | N/A | Analytic perturbation of Ahlfors |
| `[W2026b]` | $L \ge 0.51^*$ | $1.0200$ | N/A | N/A | Computer-assisted (`arXiv:2609.23236`) |
| `[Gu2026]` | $L \ge 2581/5000 = 0.5162^*$ | $1.0324$ | N/A | N/A | Computer-assisted harmonic-energy |
| `[Kaw2026-57b]` | $L \ge 521/1000 = 0.5210^*$ | $1.0420$ | $1,126$ | N/A | Harmonic-energy + 2-sector partition |
| `[NW2026-57b]` | $L \ge 261/500 = 0.5220^*$ | $1.0440$ | $1,220$ | N/A | Live `constants/57b.md` record (2026-12-16) |
| **This work** | **$L \ge 523/1000 = 0.5230^*$** | **$1.0460$** | **$720$** | **$144.2\text{ KiB}$** | **Sharp $M_K=35$ Lemma 1 + sector-aligned zero-float verifier** |
| `[Rad1943]` | $L \le \frac{\Gamma(1/3)\Gamma(5/6)}{\Gamma(1/6)} \approx 0.543259$ | $\approx 1.086518$ | N/A | N/A | Conjectured exact value (triangular lattice) |

*(Asterisk denotes computer-assisted certified lower bounds, following `teorth/optimizationproblems` notation.)*

Three structural advances drive both the $+0.0010$ improvement over `[NW2026-57b]` and the $41\%$ reduction in certificate size:

1. **Sharp-boundary Lemma 1 (`r = 93/100`, `M_K = 35`):** Choosing $M_K = 35 = 7 \times 5$ hits the exact sharp threshold of the $n \ge 7$ Fourier tail-cancellation identity for harmonics $j \in \{0, 1, 2\}$, keeping the Lagrange inversion truncation at degree 6 with zero additional tail terms while tripling the unimodal margin $F(2/(1-r^2)) - Q(1-r)$ and tightening rational Borel-Caratheodory bounds for $|l_3|, |l_4|, |l_5|$.
2. **Gap-free two-piece sector-aligned angular partition with crossing-bin refinement:** Partitioning the circle into exact interior sector bins $[\text{sec}_L, \text{sec}_R]$ plus an explicit outside complement $[\text{sec}_R, \text{sec}_L + 2\pi]$ eliminates straddling-bin fallback losses near the sector boundaries, while selective sub-bin refinement near feasibility crossings $c_{\max}(y, R, \theta) \approx m_{\min}(\theta)$ recovers up to $+0.060$ of margin on the critical $j = 2$ harmonic channel.
3. **Exact pure-integer verification architecture:** Using $S = 2^{60}$ fixed-point arithmetic (with $G = 2^{84}$ guard precision), quadrant-symmetric 1-step Taylor trigonometric bounds, lazy $A_0$-only row evaluation, 5-step Voronoi or $O(1)$ linear sub-sector cuts, and $8 \times 8$ outward-rounded block-interval pair certification, the entire certificate verifies in under 20 seconds on a single CPU core with zero floating-point operations.

---

## 3. Complete Mathematical Proof

Throughout, $\Delta = \partial_{xx} + \partial_{yy} = 4 \partial_z \partial_{\bar{z}}$ denotes the Euclidean Laplacian. Every hyperbolic domain $D \subset \mathbb{C}$ (meaning $\mathbb{C} \setminus D$ contains at least two points) carries a unique complete conformal metric $\rho_D(w)\,|dw|$ of constant Gaussian curvature $-1$, satisfying the Liouville equation

$$\Delta \log \rho_D(w) = \rho_D(w)^2 \qquad (w \in D),$$

normalized on the unit disk by $\rho_{\mathbb{D}}(z) = 2/(1 - |z|^2)$. If $\Phi : \mathbb{D} \to D$ is a holomorphic universal covering map, then $\rho_D(\Phi(z)) |\Phi'(z)| = \rho_{\mathbb{D}}(z)$ for all $z \in \mathbb{D}$. By domain monotonicity (a consequence of the Ahlfors-Schwarz lemma), if $D_1 \subseteq D_2$ are hyperbolic domains then $\rho_{D_1}(w) \ge \rho_{D_2}(w)$ for all $w \in D_1$.

### 3.1. Hyperbolic Metric Normalization and Scaling Transfer ($s_0 \uparrow 1$)

Let $f \in \mathcal{F}$ be arbitrary ($f : \mathbb{D} \to \mathbb{C}$ holomorphic, $f'(0) = 1$), and fix $s_0 \in (0, 1)$. Consider the bounded domain $U := f(s_0 \mathbb{D}) \subset \mathbb{C}$. Because $U$ is bounded and non-empty, $\mathbb{C} \setminus U$ is infinite, so $U$ is hyperbolic. Moreover, since $U$ is bounded, $\rho_U(w) \to +\infty$ as $w \to \partial U$ (comparing with a punctured disk $\{0 < |w - q| < \operatorname{diam}(U)\}$ at any boundary point $q \in \partial U$ gives $\rho_U(w) \ge (|w - q| \log(\operatorname{diam}(U)/|w - q|))^{-1}$).

Because $\rho_U : U \to (0, \infty)$ is continuous and tends to $+\infty$ at $\partial U$, it attains its global minimum

$$\tau := \inf_{w \in U} \rho_U(w) = \rho_U(w_0) > 0$$

at some interior point $w_0 \in U$. Apply the Ahlfors-Schwarz lemma to the holomorphic map $h : \mathbb{D} \to U$ given by $h(z) = f(s_0 z)$:

$$\rho_U(h(z)) |h'(z)| \le \rho_{\mathbb{D}}(z) = \frac{2}{1 - |z|^2} \qquad (z \in \mathbb{D}).$$

Evaluating at $z = 0$ (where $h'(0) = s_0 f'(0) = s_0$) yields

$$\tau s_0 \le \rho_U(f(0)) s_0 \le 2.$$

Define the translated and rescaled domain

$$\Omega := \tau (U - w_0) = \{\tau (w - w_0) : w \in U\}.$$

By scaling invariance of the hyperbolic metric, $\rho_\Omega(\zeta) = \tau^{-1} \rho_U(w_0 + \zeta/\tau)$ for all $\zeta \in \Omega$. Therefore:
1. $0 \in \Omega$,
2. $\rho_\Omega(0) = 1$, and
3. $\rho_\Omega(\zeta) \ge 1$ for all $\zeta \in \Omega$.

Now suppose we prove that every hyperbolic domain $\Omega \subset \mathbb{C}$ satisfying (1)-(3) has Euclidean inradius $\operatorname{inrad}(\Omega) \ge R$. Since $\Omega = \tau(U - w_0)$ and $U = f(s_0 \mathbb{D}) \subseteq f(\mathbb{D})$, scaling radii gives

$$\tau L_f \ge \tau \operatorname{inrad}(U) = \operatorname{inrad}(\Omega) \ge R.$$

Combining this with $\tau s_0 \le 2$ gives

$$2 L_f \ge \tau s_0 L_f \ge R s_0 \implies L_f \ge \frac{R}{2} s_0.$$

Since $s_0 \in (0, 1)$ was arbitrary, letting $s_0 \uparrow 1$ yields $L_f \ge R/2$ for every $f \in \mathcal{F}$, hence $L \ge R/2$. Taking $R = 523/500$ gives $L \ge 523/1000$.

*(Remark on strictness: even though the contradiction for each fixed $s_0$ rules out $\operatorname{inrad}(\Omega) < R$, the passage $s_0 \uparrow 1$ produces a non-strict lower bound $L \ge R/2$.)*

### 3.2. Punctured-Disk Comparison and the Radial Energy Functional $Q(d)$

Let $\Omega \subset \mathbb{C}$ be any hyperbolic domain satisfying (1)-(3) above. Define

$$H(d) := d(1 - \log d) \qquad (d \in (0, 1]).$$

Note that $H'(d) = -\log d > 0$ on $(0, 1)$, so $H$ is strictly increasing on $(0, 1]$ with $\lim_{d \downarrow 0} H(d) = 0$ and $H(1) = 1$.

**Proposition 1 (Punctured-Disk Lower Bound and Unit-Disk Containment).** *For every omitted point $p \in \mathbb{C} \setminus \Omega$ and every $w \in \Omega$ with $0 < |w - p| < 1$,*

$$\rho_\Omega(w) \ge \frac{1}{H(|w - p|)} = \frac{1}{|w - p|(1 - \log |w - p|)}.$$

*In particular, $B(0, 1) \subseteq \Omega$, i.e., $|p| \ge 1$ for every $p \in \mathbb{C} \setminus \Omega$, and $\rho_\Omega(w) \le \frac{2}{1 - |w|^2}$ for all $w \in B(0, 1)$.*

*Proof.* Fix $p \in \mathbb{C} \setminus \Omega$ and set $V := \Omega \cap \{w \in \mathbb{C} : 0 < |w - p| < 1\}$. On $\{0 < |w - p| < e\}$, the function $u(w) := 1/H(|w - p|)$ is the exact curvature-$(-1)$ hyperbolic density of the punctured disk $\{0 < |w - p| < e\}$, satisfying $\Delta \log u = u^2$ and $u(w) = 1$ on $|w - p| = 1$. For any $\eta \in (0, 1)$, set $u_\eta(w) := (1 - \eta) u(w)$ and $\phi(w) := \log u_\eta(w) - \log \rho_\Omega(w)$ on $V$. Then:

1. On $V$, $\Delta \log u_\eta = \Delta \log u = u^2 > u_\eta^2$.
2. On $\Omega \cap \{|w - p| = 1\}$, $u_\eta(w) = 1 - \eta < 1 \le \rho_\Omega(w)$, so $\phi(w) \le \log(1 - \eta) < 0$.
3. Because $\Omega$ is hyperbolic, $\mathbb{C} \setminus \Omega$ contains at least two points. For every $q \in \partial\Omega$ there exists $q' \in (\mathbb{C} \setminus \Omega) \setminus \{q\}$, so domain monotonicity against the thrice-punctured sphere $\mathbb{C} \setminus \{q, q'\}$ yields the classical puncture asymptotic
   $$\rho_\Omega(w) \ge \rho_{\mathbb{C} \setminus \{q, q'\}}(w) = \frac{1 + o(1)}{|w - q| \log(1/|w - q|)} \qquad (w \to q).$$
   Consequently:
   - If $q \in \partial\Omega \cap \{0 < |q - p| < 1\}$, then $\rho_\Omega(w) \to +\infty$ while $u_\eta(w)$ remains bounded, so $\lim_{w \to q} \phi(w) = -\infty$.
   - If $q \in \partial\Omega \cap \{|q - p| = 1\}$, then $\rho_\Omega(w) \to +\infty$ while $u_\eta(w) \to 1 - \eta$, so $\lim_{w \to q} \phi(w) = -\infty$.
   - If $p \in \partial\Omega$, then as $w \to p$ in $V$,
     $$\limsup_{w \to p} \frac{u_\eta(w)}{\rho_\Omega(w)} \le \lim_{d \downarrow 0} \frac{(1 - \eta) d \log(1/d)}{d(1 + \log(1/d))} = 1 - \eta < 1,$$
     so $\limsup_{w \to p} \phi(w) \le \log(1 - \eta) < 0$. (If $p \notin \partial\Omega$, then $p \notin \overline{V}$ and this case is vacuous.)

Hence $\limsup_{w \to \partial V} \phi(w) \le \log(1 - \eta) < 0$. If $\sup_V \phi > 0$, then $\phi$ would attain a strictly positive global maximum at an interior point $w_* \in V$, where $u_\eta(w_*) > \rho_\Omega(w_*)$ and
$$0 \ge \Delta \phi(w_*) = \Delta \log u_\eta(w_*) - \Delta \log \rho_\Omega(w_*) = u(w_*)^2 - \rho_\Omega(w_*)^2 > u_\eta(w_*)^2 - \rho_\Omega(w_*)^2 > 0,$$
a contradiction. Thus $u_\eta \le \rho_\Omega$ on $V$ for all $\eta \in (0, 1)$. Letting $\eta \downarrow 0$ yields $\rho_\Omega(w) \ge 1/H(|w - p|)$ on $V$.

For the corollary, if some $p \in \mathbb{C} \setminus \Omega$ satisfied $0 < |p| < 1$, evaluating at $w = 0 \in V$ would give $\rho_\Omega(0) \ge 1/H(|p|) > 1/H(1) = 1$, contradicting $\rho_\Omega(0) = 1$; and $p \neq 0$ since $0 \in \Omega$. Hence $B(0, 1) \subseteq \Omega$. Domain monotonicity on $B(0, 1) \subseteq \Omega$ then gives $\rho_\Omega(w) \le \rho_{B(0, 1)}(w) = 2/(1 - |w|^2)$ for all $w \in B(0, 1)$. $\square$

For a parameter $K > 0$, define the auxiliary energy function $F : [1, \infty) \to \mathbb{R}$ and the radial kernel $Q : (0, \infty) \to [0, \infty)$ by

$$F(\rho) := \log \rho - K(\rho^2 - 1), \qquad Q(d) := \begin{cases} \max(0, F(1/H(d))) & \text{if } 0 < d < 1, \\ 0 & \text{if } d \ge 1. \end{cases}$$

**Proposition 2 (Pointwise Energy Dominance and Monotonicity).** *Fix $r \in (0, 1)$ and $K > 0$, and set $x^* := 2/(1 - r^2)$. Suppose:*
1. *(Monotonicity condition) $\chi := \frac{2K}{H(1 - r)^2} < 1$, and*
2. *(Unimodal ceiling condition) $F(x^*) > Q(1 - r)$.*

*Then:*
*(a) $Q(d)$ is strictly positive and strictly decreasing on $[1 - r, 1)$ with $Q(1) = 0$.*
*(b) For every $w \in \mathbb{C}$ with $|w| = r$ and every $p \in \mathbb{C} \setminus \Omega$,*
$$F(\rho_\Omega(w)) \ge Q(|w - p|) \ge 0.$$
*(c) For any $c \ge 1$ and any $\phi \in \mathbb{R}$, the distance $|c - r e^{i\phi}| = \sqrt{c^2 + r^2 - 2cr \cos\phi}$ is strictly increasing in $c$ and strictly increasing in $\phi \in [0, \pi]$, so $Q(|c - r e^{i\phi}|)$ is non-increasing in both $c \in [1, \infty)$ and $\phi \in [0, \pi]$.*

*Proof.* Since $F'(\rho) = \rho^{-1}(1 - 2K\rho^2)$, $F$ is strictly increasing on $[1, \rho_0]$ and strictly decreasing on $[\rho_0, \infty)$, where $\rho_0 := (2K)^{-1/2}$. Condition (1) says $1/H(1 - r) < \rho_0$. Since $H$ is strictly increasing on $(0, 1]$ with $H(1) = 1$, for $d \in [1 - r, 1)$ we have $1 < 1/H(d) \le 1/H(1 - r) < \rho_0$. Hence $F(1/H(d)) > F(1) = 0$ and $d \mapsto F(1/H(d))$ is strictly decreasing on $[1 - r, 1)$, proving (a).

For (b), let $|w| = r$ and $p \in \mathbb{C} \setminus \Omega$, and set $d := |w - p|$. By Proposition 1, $|p| \ge 1$, so $d \ge 1 - r$, and $1 \le \rho_\Omega(w) \le x^*$.
- If $d \ge 1$, then $Q(d) = 0$. By unimodality of $F$ on $[1, x^*]$ and Condition (2), $F(\rho_\Omega(w)) \ge \min(F(1), F(x^*)) = \min(0, F(x^*)) = 0 = Q(d)$.
- If $1 - r \le d < 1$, then Proposition 1 gives $\frac{1}{H(d)} \le \rho_\Omega(w) \le x^*$. By unimodality of $F$ on $[1/H(d), x^*]$,
  $$F(\rho_\Omega(w)) \ge \min\left(F\left(\frac{1}{H(d)}\right), F(x^*)\right) = \min(Q(d), F(x^*)) = Q(d),$$
  because $F(x^*) > Q(1 - r) \ge Q(d)$ by Condition (2) and part (a).

For (c), $\frac{\partial}{\partial c}(c^2 + r^2 - 2cr\cos\phi) = 2(c - r\cos\phi) \ge 2(1 - r) > 0$ for all $c \ge 1$, and $\frac{\partial}{\partial \phi}(c^2 + r^2 - 2cr\cos\phi) = 2cr\sin\phi \ge 0$ on $[0, \pi]$. Combining with part (a) yields (c). $\square$

### 3.3. Sharpened Lemma 1 at $r = 93/100$, $M_K = 35$

Let $\Phi : \mathbb{D} \to \Omega$ be the holomorphic universal covering map normalized by $\Phi(0) = 0$ and $\Phi'(0) = 2$ (possible since $\rho_\Omega(0) = 1$, up to a rotation of $\mathbb{D}$). Because $B(0, 1) \subseteq \Omega$ is simply connected, the branch $g := \Phi^{-1} : B(0, 1) \to \mathbb{D}$ with $g(0) = 0$ is holomorphic and univalent on $B(0, 1)$, and satisfies

$$\rho_\Omega(w) = \frac{2 |g'(w)|}{1 - |g(w)|^2} \qquad (w \in B(0, 1)).$$

**Lemma 1A (Coefficient Bounds and Degree-6 Lagrange Inversion).** *Write $h(z) := \log(\Phi'(z)/2) = \sum_{n=1}^\infty l_n z^n$ on $\mathbb{D}$ and $g(w) = \sum_{n=1}^\infty a_n w^n$ on $B(0, 1)$. Then:*
1. $l_1 = 0$ *and* $|l_2| \le 1$.
2. *For every integer $n \ge 2$ and every $s \in (0, 1)$,*
   $$|l_n| \le \frac{-2 \log(1 - s^2)}{s^n}.$$
3. *The first six Taylor coefficients of $g$ are*
   $$a_1 = \frac{1}{2}, \quad a_2 = 0, \quad a_3 = -\frac{l_2}{24}, \quad a_4 = -\frac{l_3}{64}, \quad a_5 = \frac{7 l_2^2}{960} - \frac{l_4}{160}, \quad a_6 = \frac{5 l_2 l_3}{768} - \frac{l_5}{384}.$$

*Proof.* Pulling back $\log \rho_\Omega$ along $\Phi$ gives
$$u(z) := \log \rho_\Omega(\Phi(z)) = -\log(1 - |z|^2) - \operatorname{Re} h(z) \ge 0 \qquad (z \in \mathbb{D}),$$
with $u(0) = 0$. Expanding near $z = 0$ along $z = t e^{i\theta}$ ($t \to 0$) yields
$$0 \le u(t e^{i\theta}) = -t \operatorname{Re}(l_1 e^{i\theta}) + t^2(1 - \operatorname{Re}(l_2 e^{2i\theta})) + O(t^3).$$
First-order non-negativity gives $l_1 = 0$; second-order non-negativity for all $\theta \in \mathbb{R}$ gives $|l_2| \le 1$.

For (2), $h$ is holomorphic on $\mathbb{D}$ with $h(0) = 0$ and $\operatorname{Re} h(z) \le -\log(1 - |z|^2) =: A(s)$ on $|z| = s \in (0, 1)$. By the Borel-Caratheodory inequality (specifically, since $\frac{1}{2\pi}\int_0^{2\pi} (A(s) - \operatorname{Re} h(s e^{i\theta}))\,d\theta = A(s)$ and $A(s) - \operatorname{Re} h(s e^{i\theta}) \ge 0$, for every $n \ge 1$ we have $|l_n| s^n = |\frac{1}{\pi}\int_0^{2\pi} (A(s) - \operatorname{Re} h(s e^{i\theta})) e^{-in\theta}\,d\theta| \le \frac{1}{\pi}\int_0^{2\pi} (A(s) - \operatorname{Re} h(s e^{i\theta}))\,d\theta = 2 A(s)$), we obtain $|l_n| \le 2 A(s)/s^n = -2\log(1 - s^2)/s^n$.

For (3), integrating $\Phi'(z) = 2 \exp(l_2 z^2 + l_3 z^3 + l_4 z^4 + l_5 z^5 + O(z^6))$ term by term from $\Phi(0) = 0$ gives
$$\Phi(z) = 2z + \frac{2 l_2}{3} z^3 + \frac{l_3}{2} z^4 + \frac{2 l_4 + l_2^2}{5} z^5 + \frac{l_5 + l_2 l_3}{3} z^6 + O(z^7).$$
Substituting $z = g(w) = \frac{1}{2} w + a_2 w^2 + a_3 w^3 + a_4 w^4 + a_5 w^5 + a_6 w^6 + O(w^7)$ into $\Phi(g(w)) = w$ and equating coefficients of $w^2, \dots, w^6$ yields the exact formulas in (3) (independently cross-checked symbolically via `sympy`). $\square$

**Lemma 1 (Harmonic Energy Ceiling with Sharp $n \ge 7$ Tail Cancellation).** *Let $\Omega \subset \mathbb{C}$ be any hyperbolic domain satisfying (1)-(3) of Section 3.1, with universal cover $\Phi : \mathbb{D} \to \Omega$ ($\Phi(0) = 0, \Phi'(0) = 2$) and $h(z) = \log(\Phi'(z)/2) = \sum_{n=2}^\infty l_n z^n$. Fix $r \in (0, 1)$ and an integer $M_K$ with $1 \le M_K \le 35$, and set $K := r^2 / (4 M_K)$, $x := r^2/4$, and $U := 1 - x$. Suppose Conditions (1)-(2) of Proposition 2 hold, and suppose positive rationals $b_3, b_4, b_5$ satisfy $|l_n| \le b_n$ for $n \in \{3, 4, 5\}$ (with $b_2 := 1$). Define the degree-6 majorant polynomial*

$$p(w) := \frac{1}{2} w + c_3 w^3 + c_4 w^4 + c_5 w^5 + c_6 w^6,$$

*where $c_3 = \frac{b_2}{24}$, $c_4 = \frac{b_3}{64}$, $c_5 = \frac{7 b_2^2}{960} + \frac{b_4}{160}$, $c_6 = \frac{5 b_2 b_3}{768} + \frac{b_5}{384}$, and write $p(w)^k = \sum_{n \ge k} P_{k,n} w^n$. Set*

$$B := -\log U - K(U^{-2} - 1), \qquad S_{\mathrm{val}} := \frac{x}{U} - \frac{1}{M_K}\left(\frac{x(1 + x)}{U^3} + \frac{2x}{U^2}\right),$$

*and suppose $S_{\mathrm{val}} > 0$. Define the finite nonnegative remainder sums*

$$E_0 := \sum_{k=1}^{4} \sum_{n=k+2}^{6} \max\!\left(0,\, 1 - \frac{n^2}{M_K}\right) \frac{r^{2n}}{k} P_{k,n}^2,$$

*and, for $j \in \{1, 2\}$,*

$$E_j := \sum_{k=1}^{4} \left[ \sum_{n=k+2}^{6} \max\!\left(0,\, 1 - \frac{n^2}{M_K} + \mathbf{1}_{n+j \ge 7} \frac{|M_K - n(n+j)|}{2 M_K}\right) \frac{r^{2n}}{k} P_{k,n}^2 + \sum_{n=k+2}^{6-j} \frac{|M_K - n(n+j)|}{M_K} \frac{r^{2n+j}}{k} P_{k,n} P_{k,n+j} \right].$$

*Then:*
1. *(Zero-th harmonic, weight $1$):*
   $$\int_0^{2\pi} F(\rho_\Omega(r e^{i\theta}))\, d\theta \le T_0^{\mathrm{exact}} := 2\pi (B + E_0).$$
2. *(First and second harmonics, weight $1 + \cos(j\theta - \alpha) \ge 0$): for EVERY $j \in \{1, 2\}$ and EVERY angle $\alpha \in [0, 2\pi)$,*
   $$\int_0^{2\pi} F(\rho_\Omega(r e^{i\theta})) (1 + \cos(j\theta - \alpha))\, d\theta \le T_j^{\mathrm{exact}},$$
   *where*
   $$T_1^{\mathrm{exact}} := 2\pi (B + E_1), \qquad T_2^{\mathrm{exact}} := 2\pi \left(B + \frac{r^2}{8} + \frac{r^2 S_{\mathrm{val}}}{12} + E_2\right).$$

*Proof.* On $|w| = r$, write $F(\rho_\Omega(w)) = \log(2|g'(w)|) + \left[-\log(1 - |g(w)|^2) - K\left(\frac{4|g'(w)|^2}{(1 - |g(w)|^2)^2} - 1\right)\right]$.

*Step 1: Harmonic part $\log(2|g'(w)|)$.* Because $g$ is univalent on $B(0, 1)$, $2g'(w)$ is non-vanishing on $B(0, 1)$ with $2g'(0) = 1$, so $\log(2g'(w))$ is holomorphic on $B(0, 1)$ with power series
$$\log(2g'(w)) = \log(1 + 6 a_3 w^2 + O(w^3)) = 6 a_3 w^2 + O(w^3).$$
Hence its mean value on $|w| = r$ is $0$, its first Fourier harmonic is $0$ (since $a_2 = 0$), and its second harmonic satisfies
$$\frac{1}{2\pi} \int_0^{2\pi} \log(2|g'(r e^{i\theta})|) \cos(2\theta - \alpha)\, d\theta = \frac{r^2}{2} \operatorname{Re}(6 a_3 e^{i\alpha}) \le 3 r^2 |a_3| = \frac{r^2 |l_2|}{8} \le \frac{r^2}{8}.$$

*Step 2: Exact power-series identity for the nonlinear part.* Since $|g(w)| < 1$ on $|w| = r$, both $-\log(1 - |g|^2) = \sum_{k=1}^\infty \frac{1}{k} |g|^{2k}$ and the derivative identity
$$\frac{4 |g'(w)|^2}{(1 - |g(w)|^2)^2} = 4 |g'(w)|^2 \sum_{k=1}^\infty k |g(w)|^{2k-2} = 4 \sum_{k=1}^\infty \frac{1}{k} |(g(w)^k)'|^2$$
converge uniformly on $|w| = r$. Write $g(w)^k = \sum_{n=k}^\infty b_{k,n} w^n$, so $(g(w)^k)' = \sum_{n=k}^\infty n b_{k,n} w^{n-1}$. Using $4K = r^2 / M_K$, the factor $r^2$ in $4K$ cancels the factor $r^{-2}$ in $|(g(r e^{i\theta})^k)'|^2$, yielding the uniformly convergent Fourier expansion on $|w| = r$:
$$-\log(1 - |g(r e^{i\theta})|^2) - K\left(\frac{4|g'(r e^{i\theta})|^2}{(1 - |g(r e^{i\theta})|^2)^2} - 1\right) = K + \sum_{k=1}^\infty \frac{1}{k} \sum_{n, m \ge k} \left(1 - \frac{nm}{M_K}\right) b_{k,n} \overline{b_{k,m}} r^{n+m} e^{i(n-m)\theta}.$$

*Step 3: Separating leading terms ($n = k$ and $n = k + 1$).* By Lemma 1A, $b_{k,k} = a_1^k = 2^{-k}$, $b_{k,k+1} = 0$, and $b_{k,k+2} = k 2^{1-k} a_3$.
- The diagonal $n = m = k$ terms sum to
  $$K + \sum_{k=1}^\infty \frac{1}{k}\left(1 - \frac{k^2}{M_K}\right) x^k = K - \log(1 - x) - \frac{x}{M_K(1-x)^2} = -\log U - K(U^{-2} - 1) = B,$$
  using $K = x / M_K$.
- For $j = 1$, the pairs $(n, m) = (k, k+1)$ and $(k+1, k)$ vanish because $b_{k,k+1} = 0$.
- For $j = 2$, integrating against $\cos(2\theta - \alpha) = \frac{1}{2}(e^{i(2\theta-\alpha)} + e^{-i(2\theta-\alpha)})$ extracts the pairs $(k+2, k)$ and $(k, k+2)$, whose total contribution is
  $$\operatorname{Re}\!\left(e^{i\alpha} \sum_{k=1}^\infty \frac{1}{k}\left(1 - \frac{k(k+2)}{M_K}\right) b_{k,k+2} b_{k,k} r^{2k+2}\right) = \operatorname{Re}\!\left(2 a_3 r^2 e^{i\alpha} \sum_{k=1}^\infty \left(1 - \frac{k(k+2)}{M_K}\right) x^k\right) = \operatorname{Re}(2 a_3 r^2 e^{i\alpha}) S_{\mathrm{val}}.$$
  Since $S_{\mathrm{val}} > 0$ and $|a_3| \le 1/24$, this is bounded above by $2 r^2 (1/24) S_{\mathrm{val}} = r^2 S_{\mathrm{val}}/12$.

*Step 4: Sharp $n \ge 7$ tail cancellation.* All remaining terms satisfy $n \ge k + 2$ and $m \ge k + 2$ (as $b_{k,k+1} = 0$ and $|n - m| = j \le 2$). Set $u_{k,n} := |b_{k,n}| r^n \ge 0$.
- For $j = 0$, the remaining contribution is $\sum_{k=1}^\infty \frac{1}{k} \sum_{n \ge k+2} (1 - n^2/M_K) u_{k,n}^2$. For every $n \ge 7$, $1 - n^2/M_K \le 1 - 49/35 < 0$, so all terms with $n \ge 7$ (hence all $k \ge 5$) are non-positive and may be dropped. For $1 \le k \le 4$ and $k + 2 \le n \le 6$, the triangle inequality on Lemma 1A gives $|b_{k,n}| \le P_{k,n}$, yielding the upper bound $E_0$.
- For $j \in \{1, 2\}$, the remaining contribution is bounded above by
  $$\sum_{k=1}^\infty \frac{1}{k} \left[ \sum_{n \ge k+2} \left(1 - \frac{n^2}{M_K}\right) u_{k,n}^2 + \sum_{n \ge k+2} \left|1 - \frac{n(n+j)}{M_K}\right| u_{k,n} u_{k,n+j} \right].$$
  Apply the AM-GM inequality $u_{k,n} u_{k,n+j} \le \frac{1}{2}(u_{k,n}^2 + u_{k,n+j}^2)$ to every cross-term with $n + j \ge 7$, leaving cross-terms with $n + j \le 6$ explicit. After redistributing these AM-GM halves, the total coefficient of $u_{k,n}^2$ for any $n \ge 7$ is at most
  $$\left(1 - \frac{n^2}{M_K}\right) + \frac{1}{2}\left|1 - \frac{n(n+j)}{M_K}\right| + \frac{1}{2}\left|1 - \frac{(n-j)n}{M_K}\right|$$
  (the third term is absent if $n - j < k + 2$, which only makes the coefficient smaller). Because $n \ge 7$, $j \in \{1, 2\}$, and $M_K \le 35$, we have
  $$(n - j)n \ge 5 \cdot 7 = 35 \ge M_K, \qquad n^2 > M_K, \qquad n(n+j) > M_K.$$
  All three expressions inside the absolute values are non-positive (or non-negative after negation), so the absolute values open cleanly and cancel identically:
  $$\left(1 - \frac{n^2}{M_K}\right) + \frac{1}{2}\left(\frac{n(n+j)}{M_K} - 1\right) + \frac{1}{2}\left(\frac{(n-j)n}{M_K} - 1\right) = \frac{2M_K - 2n^2 + (n^2 + nj - M_K) + (n^2 - nj - M_K)}{2M_K} = 0.$$
  Thus EVERY term with $n \ge 7$ (and in particular every $k \ge 5$) contributes at most $0$. The remaining terms have $1 \le k \le 4$ and $k + 2 \le n \le 6$, with $|b_{k,n}| \le P_{k,n}$, yielding exactly $E_j$. Multiplying by $2\pi$ completes the proof. $\square$

**Instantiated Exact Parameters (Certified Live in Layer 1A of `verify_c57b_v2.py`):**

- $r = 93/100$, $M_K = 35$, $K = r^2 / (4 M_K) = 8649/1400000$.
- Condition (1): $\chi = 2K / H(7/100)^2 \approx 0.188315 < 1$.
- Condition (2): $F(2/(1 - r^2)) - Q(7/100) \approx +0.073144 > 0$.
- Rational Borel-Caratheodory bounds:
  - $n = 3$ at $s_3 = 73/100$: $|l_3| < b_3 = 1957/500 = 3.914$,
  - $n = 4$ at $s_4 = 17/20$: $|l_4| < b_4 = 614/125 = 4.912$,
  - $n = 5$ at $s_5 = 9/10$: $|l_5| < b_5 = 45/8 = 5.625$.
- Certified strict upper thresholds:
  - $T_0 = 761810747/500000000 = 1.523621494 > T_0^{\mathrm{exact}} \approx 1.52362149302$,
  - $T_1 = 307379259/200000000 = 1.536896295 > T_1^{\mathrm{exact}} \approx 1.53689629463$,
  - $T_2 = 46386273/20000000 = 2.319313650 > T_2^{\mathrm{exact}} \approx 2.31931364959$.

### 3.4. Geometric Parameter Space $(h, a, b)$ and Exact Exclusion Bound $b_{\max}(R, a, \delta_0)$

Assume for contradiction that a normalized domain $\Omega$ (satisfying (1)-(3) of Section 3.1) has $\operatorname{inrad}(\Omega) < R := 523/500$. Then every open disk $B(y, R) \subset \mathbb{C}$ meets the closed omitted set $E := \mathbb{C} \setminus \Omega$. Fix $\delta_0 := 9/25 = 0.36 \in (0, \pi/2)$.

1. **Closest omitted point $p_1$:** Since $B(0, R) \cap E \neq \emptyset$ and $E$ is closed with $E \cap B(0, 1) = \emptyset$ (Proposition 1), the minimum modulus $a := \min_{p \in E} |p|$ is attained at some $p_1 \in E$ satisfying $1 \le a < R$.
2. **Second omitted point $p_2$ outside the $\delta_0$-cone:** Define $E_{\delta_0} := \{p \in E : \operatorname{dist}_{S^1}(\arg p, \arg p_1) \ge \delta_0\}$. Let
   $$s := \sqrt{R^2 - a^2 \sin^2\delta_0} - a\cos\delta_0.$$
   Since $a < R$ and $\delta_0 \in (0, \pi/2)$, we have $a^2 \sin^2\delta_0 < R^2$ and $R^2 - a^2\sin^2\delta_0 > a^2\cos^2\delta_0$, so $s > 0$. Consider the open disk $B(y_*, R)$ centered at $y_* := -s \frac{p_1}{|p_1|}$. For any $w = \rho e^{i(\arg p_1 + \phi)}$ with $\rho \ge a$ and $|\phi| < \delta_0$, we have $\cos\phi > \cos\delta_0 > 0$, hence
   $$|w - y_*|^2 = \rho^2 + 2s\rho\cos\phi + s^2 > a^2 + 2sa\cos\delta_0 + s^2 = R^2.$$
   Because every $p \in E$ has $|p| \ge a$, NO point of $E \setminus E_{\delta_0}$ lies in $B(y_*, R)$. Since $B(y_*, R) \cap E \neq \emptyset$, there exists $p \in E_{\delta_0} \cap B(y_*, R)$, and by the triangle inequality $|p| < R + s$. Thus $E_{\delta_0} \cap \overline{B}(0, R + s)$ is nonempty and compact, so $b := \min_{p \in E_{\delta_0}} |p|$ is attained at some $p_2 \in E_{\delta_0}$ satisfying
   $$a \le b < b_{\max}(R, a, \delta_0) := R + \sqrt{R^2 - a^2\sin^2\delta_0} - a\cos\delta_0.$$
   Differentiating in $a \in [1, R]$ gives
   $$\frac{\partial}{\partial a} b_{\max}(R, a, \delta_0) = -\frac{a\sin^2\delta_0}{\sqrt{R^2 - a^2\sin^2\delta_0}} - \cos\delta_0 < 0,$$
   so $b_{\max}(R, a, \delta_0)$ is strictly decreasing in $a$. In particular, on every parameter box $a \in [a_0, a_1]$ we have $b \le b_{\max}(R, a_0, \delta_0)$, and globally $b \le b_{\max}(R, 1, \delta_0) < b_{\mathrm{top}} := 219/200 = 1.095$.
3. **Symmetry normalization:** Let $\Delta := \operatorname{dist}_{S^1}(\arg p_1, \arg p_2) \in [\delta_0, \pi]$ and $h := (\pi - \Delta)/2 \in [0, (\pi - \delta_0)/2]$. Rotating and (if necessary) reflecting $\Omega$ across the real axis preserves all hypotheses on $\Omega$ and places
   $$p_1 = a e^{-ih}, \qquad p_2 = b e^{i(\pi + h)},$$
   with $h \in [0, h_{\mathrm{top}}]$ where $h_{\mathrm{top}} := 1391/1000 = 1.391 > (\pi - \delta_0)/2 \approx 1.390796$. Furthermore, every omitted point $p \in E$ satisfies:
   $$|p| \ge m_{\min}(\arg p) := \begin{cases} b & \text{if } \operatorname{dist}_{S^1}(\arg p, -h) \ge \delta_0, \\ a & \text{otherwise.} \end{cases}$$

Hence the 3D compact parameter region
$$\mathcal{P} := \left\{(h, a, b) : 0 \le h \le h_{\mathrm{top}},\; 1 \le a \le R,\; a \le b \le b_{\max}(R, a, \delta_0)\right\}$$
exhausts every counterexample with $\operatorname{inrad}(\Omega) < R$.

### 3.5. Decoupled Two-Sector Witness Geometry and Sector-Aligned Partition

Let $B = [h_0, h_1] \times [a_0, a_1] \times [b_0^{\mathrm{eff}}, b_1^{\mathrm{eff}}]$ be a leaf box in the binary partition of $\mathcal{P}$, where $h_0 < h_1$, $a_0 < a_1$, $b_0^{\mathrm{eff}} = \max(b_0, a_0)$, and $b_1^{\mathrm{eff}} = \min(b_1, b_m)$ for a certified upper bound $b_m \ge b_{\max}(R, a_0, \delta_0)$.

For any domain $\Omega$ with parameters $(h, a, b) \in B$, the two boundary omitted points $p_1 = a e^{-ih}$ and $p_2 = b e^{i(\pi + h)}$ split the circle $S^1$ into two interior-disjoint true arcs:
$$\mathcal{A}_U(h) := [-h,\; \pi + h], \qquad \mathcal{A}_L(h) := [\pi + h,\; 2\pi - h].$$
Notice that $\mathcal{A}_U(h)$ and $\mathcal{A}_L(h)$ meet only at the two endpoints $\pi + h$ and $-h \equiv 2\pi - h$ (since $0 \le h \le h_{\mathrm{top}} < \pi/2$). Inside these true arcs lie the box-uniform conservative cut sectors
$$\mathcal{S}_U := [-h_0^{\mathrm{lo}},\, \pi^{\mathrm{lo}} + h_0^{\mathrm{lo}}] \subseteq \mathcal{A}_U(h), \qquad \mathcal{S}_L := [\pi^{\mathrm{hi}} + h_1^{\mathrm{hi}},\, (2\pi)^{\mathrm{lo}} - h_1^{\mathrm{hi}}] \subseteq \mathcal{A}_L(h),$$
since $h_0^{\mathrm{lo}} \le h_0 \le h \le h_1 \le h_1^{\mathrm{hi}}$ and $\pi^{\mathrm{lo}} \le \pi \le \pi^{\mathrm{hi}}$.

**Soundness of the Decoupled Fourier Violation Criterion.** Suppose we construct nonnegative measurable functions $g_U$ supported on $\mathcal{A}_U(h)$ and $g_L$ supported on $\mathcal{A}_L(h)$ such that $0 \le g_U(\theta) \le F(\rho_\Omega(r e^{i\theta}))$ on $\mathcal{A}_U(h)$ and $0 \le g_L(\theta) \le F(\rho_\Omega(r e^{i\theta}))$ on $\mathcal{A}_L(h)$. Because $\mathcal{A}_U(h)$ and $\mathcal{A}_L(h)$ are interior-disjoint in $S^1$ (overlapping only on a measure-zero pair of endpoints), the sum $g := g_U + g_L$ satisfies $0 \le g(\theta) \le F(\rho_\Omega(r e^{i\theta}))$ almost everywhere on $S^1$. Applying Lemma 1 with weight $1$ (for $j = 0$) and nonnegative weight $1 + \cos(j\theta - \alpha) \ge 0$ (for $j \in \{1, 2\}$ and all $\alpha \in [0, 2\pi)$) yields
$$\int_0^{2\pi} g(\theta)\, d\theta \le T_0^{\mathrm{exact}} < T_0, \qquad \int_0^{2\pi} g(\theta)(1 + \cos(j\theta - \alpha))\, d\theta \le T_j^{\mathrm{exact}} < T_j \quad (j \in \{1, 2\}).$$
Defining the additive Fourier functionals
$$s_0 := \int_0^{2\pi} g(\theta)\,d\theta = s_0(U) + s_0(L), \qquad C_j := \int_0^{2\pi} g(\theta)\cos(j\theta)\,d\theta = C_j(U) + C_j(L), \qquad S_j := \int_0^{2\pi} g(\theta)\sin(j\theta)\,d\theta = S_j(U) + S_j(L),$$
and taking the supremum over $\alpha \in [0, 2\pi)$ for $j \in \{1, 2\}$ gives
$$s_0 \le T_0, \qquad s_0 + \sqrt{C_1^2 + S_1^2} \le T_1, \qquad s_0 + \sqrt{C_2^2 + S_2^2} \le T_2.$$
Consequently, if rigorous lower/enclosure bounds $s_0^{\mathrm{lo}} \le s_0$, $C_j \in [C_j^{\mathrm{lo}}, C_j^{\mathrm{hi}}]$, $S_j \in [S_j^{\mathrm{lo}}, S_j^{\mathrm{hi}}]$ satisfy $s_0^{\mathrm{lo}} > T_0^{\mathrm{hi}}$, or for some $j \in \{1, 2\}$ either $s_0^{\mathrm{lo}} > T_j^{\mathrm{hi}}$ or
$$(T_j^{\mathrm{hi}} - s_0^{\mathrm{lo}})^2 < n_j^2 + m_j^2, \qquad n_j := \operatorname{dist}(0, [C_j^{\mathrm{lo}}, C_j^{\mathrm{hi}}]),\quad m_j := \operatorname{dist}(0, [S_j^{\mathrm{lo}}, S_j^{\mathrm{hi}}]),$$
then Lemma 1 is strictly violated (with zero square roots needed in the final test).

**Sector Witnesses and Exact Shifted-Support Disjointness.** Fix a sector side (upper or lower) with true arc $\mathcal{A} = [\theta_L, \theta_R]$ (where $(\theta_L, \theta_R) = (-h, \pi + h)$ on the upper side and $(\pi + h, 2\pi - h)$ on the lower side) and conservative cut sector $\mathcal{S} = [\text{sec}_L, \text{sec}_R] \subseteq [\theta_L, \theta_R]$ (so $\theta_L \le \text{sec}_L$ and $\text{sec}_R \le \theta_R$). On each side, the certificate specifies either:
- **Leaf mode (`"L"`):** Uses only the two boundary omitted points at angles $\theta_L, \theta_R$, choosing any cut $u_{\mathrm{base}} \in [\text{sec}_L, \text{sec}_R]$. The left boundary witness integrates the radial kernel from $\theta_L$ rightward over duration $k_{e,L}\Delta\theta \le u_{\mathrm{base}} - \text{sec}_L \le u_{\mathrm{base}} - \theta_L$, so its support $[\theta_L,\, \theta_L + k_{e,L}\Delta\theta]$ lies inside $[\theta_L, u_{\mathrm{base}}]$. Symmetrically, the right boundary witness integrates from $\theta_R$ leftward over duration $k_{\ell,R}\Delta\theta \le \text{sec}_R - u_{\mathrm{base}} \le \theta_R - u_{\mathrm{base}}$, so its support $[\theta_R - k_{\ell,R}\Delta\theta,\, \theta_R]$ lies inside $[u_{\mathrm{base}}, \theta_R]$. Both sub-arcs are interior-disjoint and contained in $\mathcal{A} = [\theta_L, \theta_R]$.
- **Ball-witness mode (`"B"`):** Supplies a rational test center $y = (y_x, y_y) \in \mathbb{Q}^2$ with $|y| < R$, a bin count $K_{\mathrm{bins}} \in [4, 1024]$, a crossing-refinement factor $f_{\mathrm{sub}} \in [1, 16]$, and a cut-mode flag $v \in \{0, 1\}$. Since $B(y, R) \cap E \neq \emptyset$, there exists an omitted point $p_3 = c e^{i\theta} \in E$ with $|p_3 - y| < R$.
  - If $y = (0, 0)$, then $c < R =: c_{\max}(0, R, \theta)$ uniformly for all $\theta$.
  - If $y \neq 0$, write $y = |y| e^{i\phi}$; solving $|c e^{i\theta} - |y| e^{i\phi}| < R$ yields
    $$c < c_{\max}(y, R, \theta) := |y|\cos\alpha + \sqrt{R^2 - |y|^2 \sin^2\alpha}, \qquad \alpha := \operatorname{dist}_{S^1}(\theta, \phi) \in [0, \pi].$$
    For $\alpha \in (0, \pi)$,
    $$\frac{d}{d\alpha} c_{\max} = -|y|\sin\alpha \left(1 + \frac{|y|\cos\alpha}{\sqrt{R^2 - |y|^2\sin^2\alpha}}\right) < 0$$
    (since $|y| < R \implies |y||\cos\alpha| < \sqrt{R^2 - |y|^2\sin^2\alpha}$), so $c_{\max}$ is strictly decreasing in $\alpha \in [0, \pi]$. Thus, on any angular interval $I = [t_0, t_1]$ with lower angular distance bound $\alpha_{\min} \in [0, \pi]$ satisfying $\alpha_{\min} \le \inf_{\theta \in I} \operatorname{dist}_{S^1}(\theta, \phi)$, every omitted point $p_3 \in B(y, R) \cap E$ with $\arg(p_3) \in I$ must satisfy
    $$m_{\min}(I) \le |p_3| < |y|\cos(\alpha_{\min}) + \sqrt{R^2 - |y|^2 \sin^2(\alpha_{\min})},$$
    where $m_{\min}(I) = b_0^{\mathrm{lo}}$ if $\inf_{\theta \in I} \operatorname{dist}_{S^1}(\theta, [-h_1^{\mathrm{hi}}, -h_0^{\mathrm{lo}}]) \ge \delta_0^{\mathrm{hi}}$ and $m_{\min}(I) = a_0^{\mathrm{lo}}$ otherwise.
  - **Gap-free 2-piece partition of $S^1$:** The verifier covers the full circle $S^1$ with ZERO gaps by checking:
    1. The outside complement $[\text{sec}_R, \text{sec}_L + (2\pi)^{\mathrm{hi}}]$: any sub-bin where $c_{\max} \ge m_{\min}$ safely falls back to emitting the 2-point baseline (`base_vec`), while infeasible outside bins ($c_{\max} < m_{\min}$) are rigorously eliminated.
    2. The inside sector $[\text{sec}_L, \text{sec}_R]$ partitioned into $K_{\mathrm{bins}}$ contiguous bins $[a_j, b_j]$. When $f_{\mathrm{sub}} > 1$, boundary bins ($j < 2$ or $j \ge K_{\mathrm{bins}} - 2$) and crossing bins ($c_{\max} < m_{\min} + 4/100$) are subdivided into $f_{\mathrm{sub}}$ sub-bins. For each feasible sub-bin $[t_{\mathrm{lo}}, t_{\mathrm{hi}}] \subseteq [\text{sec}_L, \text{sec}_R]$ with modulus upper bound $c_{\mathrm{hi}}$, choosing ANY cuts $u_0 \in [\text{sec}_L, t_{\mathrm{lo}}]$ and $u_1 \in [t_{\mathrm{hi}}, \text{sec}_R]$ gives three pairwise interior-disjoint sub-arcs inside $\mathcal{A} = [\theta_L, \theta_R]$:
       - Left endpoint witness anchored at $\theta_L \le \text{sec}_L$ with duration $k_{e,L}\Delta\theta \le u_0 - \text{sec}_L \le u_0 - \theta_L$, supported on $[\theta_L,\, \theta_L + k_{e,L}\Delta\theta] \subseteq [\theta_L, u_0]$;
       - Middle witness anchored at $\theta_{p_3} \in [t_{\mathrm{lo}}, t_{\mathrm{hi}}]$ with left duration $k_{\ell,M}\Delta\theta \le t_{\mathrm{lo}} - u_0 \le \theta_{p_3} - u_0$ and right duration $k_{e,M}\Delta\theta \le u_1 - t_{\mathrm{hi}} \le u_1 - \theta_{p_3}$, supported on $[\theta_{p_3} - k_{\ell,M}\Delta\theta,\, \theta_{p_3} + k_{e,M}\Delta\theta] \subseteq [u_0, u_1]$;
       - Right endpoint witness anchored at $\theta_R \ge \text{sec}_R$ with duration $k_{\ell,R}\Delta\theta \le \text{sec}_R - u_1 \le \theta_R - u_1$, supported on $[\theta_R - k_{\ell,R}\Delta\theta,\, \theta_R] \subseteq [u_1, \theta_R]$.
       Hence $\operatorname{supp}(g_U) \subseteq \mathcal{A}_U(h)$, $\operatorname{supp}(g_L) \subseteq \mathcal{A}_L(h)$, and all six sub-arc supports across both sectors are pairwise interior-disjoint in $S^1$. (If $c_{\mathrm{hi}}$ exceeds the table range or yields $s_0 < s_0^{\mathrm{base}}$, the verifier safely emits `base_vec`.)
  - Because $p_3$ lies in at least one feasible bin (inside or outside) and $p_4$ independently lies in at least one feasible bin for the opposite sector, verifying the Fourier violation for EVERY pair $(u, \ell) \in \mathcal{U} \times \mathcal{L}$ of feasible bin outcomes rules out all possible positions of $(p_3, p_4)$ simultaneously, yielding a contradiction on the entire box $B$.

### 3.6. Exact Zero-Float Integer Interval Arithmetic and Optimizations

All computations in [verify_c57b_v2.py](file:///home/ntiruviluamala/math-wave/records/C_57b_v2/verify_c57b_v2.py) are performed exclusively in Python arbitrary-precision integers (`int`) and exact rationals (`fractions.Fraction`), with zero `float` literals, zero `float()` calls, zero `/` true-division operators, and zero `assert` statements (enforced both by a built-in AST self-audit and an external AST scanner).

- **Dual fixed-point scales:** Guard scale $G = 2^{84}$ ($\approx 1.93 \times 10^{25}$) is used for Machin's $\pi$ formula, range-reduced Taylor `log` (128-point exact table), Taylor `sin`/`cos`/`atan2`, Lemma 1 verification, and `ExactArcTable` precomputation. Operational scale $S = 2^{60}$ ($\approx 1.15 \times 10^{18}$) is used for sector bin evaluation. Every conversion rounds strictly outward (`g_to_s_lo` uses `>> 24`; `g_to_s_hi` uses ceiling right shift `-((-x) >> 24)`).
- **Quadrant-symmetric 1-step Taylor trigonometric bounds:** A precomputed table of $\_TRIG\_N = 1024$ points on $[0, \pi/2]$ (computed at guard scale $G$) provides $O(1)$ rigorous point bounds `fast_sin_cos_pt_s` with remainder $|d|^2/2$ ($\approx 2.3 \times 10^{-6}$ width). On intervals $[a_s, b_s]$, `cos_sin_interval_s` uses an exact same-quadrant monotonicity check (verifying strict exclusion of all multiples of $\pi/2$ via `HALF_PI_S` intervals) and otherwise inspects every enclosed multiple $k\pi/2$ to include $\pm S$ extrema.
- **Exact cumulative arc-integral table (`ExactArcTable`):** On the modulus grid $c_{\mathrm{ic}} = 1 + \mathrm{ic}/1200$ ($\mathrm{ic} \in \{0, \dots, 1119\}$) and angle step $\Delta\theta = \pi / 2048$ (with active support $m < 720$, since $d \ge 1$ beyond $720 \Delta\theta$), each bin $m$ evaluates a single nonnegative piecewise-constant lower bound $q_m \le Q(|c_{\mathrm{ic}} - r e^{i(m+1)\Delta\theta}|)$ using a monotone 4096-entry $d^2$-indexed table `q_tab` (whose monotonicity is verified in Positive Control P5). Because the exact same step function $\tilde{q}$ is integrated against $1$, $\cos(j\phi)$, and $\sin(j\phi)$ (using exact antiderivatives $\int_{m\Delta\theta}^{(m+1)\Delta\theta}\cos(j\phi)\,d\phi = (\sin(j(m+1)\Delta\theta) - \sin(jm\Delta\theta))/j$), the resulting cumulative vectors $(A_0, A_{c1}, A_{s1}, A_{c2}, A_{s2})$ rigorously lower-bound $s_0$ and enclose $(C_1, S_1, C_2, S_2)$ for one concrete valid lower-bound function $g$.
- **Sound acceleration layers:**
  1. *Lazy $A_0$-only rows:* `eval_sector_lazy_s` computes only the scalar $s_0$ for every feasible bin first. Any pair $(u, \ell)$ already refuted by $j = 0$ ($s_0(u) + s_0(\ell) > T_0^{\mathrm{hi}}$) is certified without ever computing trigonometric harmonics $(C_1, S_1, C_2, S_2)$ for bins that only participate in $j = 0$-refuted pairs.
  2. *Cut-choice soundness:* Whether linear (`v = 0`) or 5-step Voronoi (`v = 1`), the cut $u_0 \in [\text{sec}_L, t_{\mathrm{lo}}]$ and $u_1 \in [t_{\mathrm{hi}}, \text{sec}_R]$ is purely a heuristic partition of the integration domain; ANY values in those intervals yield a sound disjoint sub-arc decomposition.
  3. *Outward-rounded $8 \times 8$ block-interval pair checking:* After sorting active bins by $s_0$, `_make_blocks` groups up to 8 bins into a conservative componentwise bounding box $(b_0 = \min s_0,\; [\min c_{jl}, \max c_{jh}],\; [\min s_{jl}, \max s_{jh}])$. If two $8 \times 8$ blocks violate $T_0$, $T_1$, or $T_2$ at the bounding-box level, all 64 pairs are rigorously certified in $O(1)$ time; otherwise the verifier falls back to exact element-wise checking for every pair in the block pair.

---

## 4. Certificate Summary, Replay, and Control Suite

### 4.1. Exact Replay Command

```bash
cd /home/ntiruviluamala/math-wave/records/C_57b_v2
python3 -W error verify_c57b_v2.py
```

Requirements: Python 3.10+ standard library only (zero third-party packages).

### 4.2. Per-Slab Certificate Breakdown (`cert_c57b_v2.json`, 147,684 bytes)

| Slab | $h$-interval | Leaves | 2-pt | 3-pt | 4-pt | Sectors (`v=0` / `v=1`) |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| 0 | $[0,\; 3/100]$ | 100 | 0 | 0 | 100 | 94 / 106 |
| 1 | $[3/100,\; 3/50]$ | 99 | 0 | 0 | 99 | 89 / 109 |
| 2 | $[3/50,\; 9/100]$ | 103 | 0 | 0 | 103 | 104 / 102 |
| 3 | $[9/100,\; 3/25]$ | 125 | 0 | 0 | 125 | 139 / 111 |
| 4 | $[3/25,\; 3/20]$ | 107 | 0 | 0 | 107 | 122 / 92 |
| 5 | $[3/20,\; 19/100]$ | 85 | 0 | 0 | 85 | 107 / 63 |
| 6 | $[19/100,\; 23/100]$ | 47 | 0 | 2 | 45 | 67 / 25 |
| 7 | $[23/100,\; 7/25]$ | 25 | 0 | 3 | 22 | 31 / 16 |
| 8 | $[7/25,\; 33/100]$ | 11 | 1 | 2 | 8 | 14 / 4 |
| 9 | $[33/100,\; 9/20]$ | 10 | 1 | 5 | 4 | 13 / 0 |
| 10 | $[9/20,\; 3/5]$ | 2 | 0 | 1 | 1 | 3 / 0 |
| 11 | $[3/5,\; 4/5]$ | 1 | 1 | 0 | 0 | 0 / 0 |
| 12 | $[4/5,\; 1]$ | 1 | 1 | 0 | 0 | 0 / 0 |
| 13 | $[1,\; 6/5]$ | 1 | 1 | 0 | 0 | 0 / 0 |
| 14 | $[6/5,\; 1391/1000]$ | 3 | 2 | 1 | 0 | 1 / 0 |
| **Total** | **$[0,\; 1391/1000]$** | **720** | **7** | **14** | **699** | **784 / 628** |

- Total tree nodes: `1,425` (`705` internal splits + `720` leaves, `0` pruned nodes).
- Certificate SHA-256: `f4f42bcf1a04ac9986d0acbba5d4870ec493c5556b0c609d4d0b0c67081ea3b2`.
- Canonical verification payload SHA-256: `ca6cbd2155f742c5b18fab83dc5535c645d2aee2fc3da27031547fe32c229c5f`.

### 4.3. Layer 2 Positive Controls (5/5 Executed Live)

- **P1 (`P1_identities`):** Verifies $\sin^2 x + \cos^2 x \ni 1$ at 25 rational multiples of $\pi/7$ on both guard scale $G$ and fast Taylor LUT scale $S$, plus $\log(7/13) + \log(19/11) = \log(133/143)$ in guard intervals.
- **P2 (`P2_disk`):** Verifies that the disk $B(0, 2)$ ($\operatorname{inrad} = 2 > R$) has exact energy integral $2\pi B < T_0$ (cannot be falsely refuted).
- **P3 (`P3_strip`):** Verifies via rigorous 1,024-subinterval interval quadrature over $[0, 2\pi]$ that the vertical strip $\{|\operatorname{Re} w| < \pi/2\}$ ($\rho(w) = \sec(\operatorname{Re} w)$, $\operatorname{inrad} = \pi/2 > R$) satisfies both $I_0 < T_0$ and $I_2 < T_2$.
- **P4 (`P4_rademacher`):** Verifies that 3 alternating omitted points at spacing $2\pi/3$ and modulus $1.08652$ (a 3-point subset of Rademacher's 6 nearest triangular-lattice vertices) produce an energy lower bound strictly below $T_0$ (cannot be falsely refuted).
- **P5 (`P5_table_monotone`):** Verifies global monotonicity of `q_tab` across all 4,096 entries and monotonicity of `A0` in both angle index $m$ and modulus index $\mathrm{ic}$.

### 4.4. Layer 3 Hostile Planted-Error Negative Controls (13/13 Cleanly Rejected)

Every run of `verify_c57b_v2.py` mutates the verified certificate in 13 distinct adversarial ways and confirms that every mutation raises `ValueError`:

| Control | Adversarial Mutation | Failure Mechanism Caught |
| :---: | :--- | :--- |
| N1 | Replace a certified leaf with `{"t": "prune"}` | Unsound prune on non-empty $b$-interval |
| N2 | Shrink `h_top` to `139/100` ($< (\pi - \delta_0)/2$) | Incomplete angular cover check |
| N3 | Shrink `b_top` to `108/100` ($< b_{\max}(R, 1, \delta_0)$) | Incomplete modulus cover check |
| N4 | Tamper root `bm` clamp to `105/100` | Unsound `bm < b_max(R, a0, delta0)` check |
| N5 | Claim $R = 5433/5000$ (above Rademacher) | Leaf energy check fails on true extremal |
| N6 | Move a ball test center to $(11/10, 0)$ ($|y| \ge R$) | Test-ball radius constraint $|y| < R$ |
| N7 | Tamper `M_K = 36` ($7 \cdot 5 = 35 < 36$) | Lemma 1 $n \ge 7$ tail-cancellation guard |
| N8 | Tamper `M_K = 18` | Lemma 1 Condition (2) $F(x^*) > Q(1 - r)$ guard |
| N9 | Inject decimal float string `"1.048"` into `R` | Strict integer/fraction parser `parse_strict_rat` |
| N10 | Move a split midpoint outside $[a_0, a_1]$ | Binary partition completeness check |
| N11 | Lower `T0` to `1500/1000` ($< T_0^{\mathrm{exact}}$) | Lemma 1 strict threshold check |
| N12 | Set `target_L = 525/1000` ($\neq R/2$) | Consistency check $2 \cdot \text{target\_L} = R$ |
| N13 | Set `table.DC = "-1/8"` (negative modulus step) | Table validation and negative-index aliasing guard |

---

## 5. External Citation Exact-Hypothesis Verification Table

| Citation | Theorem / Fact Invoked | Exact Hypotheses in Primary Source | Verified Match in This Proof |
| :--- | :--- | :--- | :--- |
| `[Lan1929]` Landau (1929) | Existence and definition of $L = \inf_{f \in \mathcal{F}} L_f > 0$ | $f : \mathbb{D} \to \mathbb{C}$ holomorphic, $f'(0) = 1$, Euclidean disks in $f(\mathbb{D})$ | Exact match (Section 1, 3.1). |
| `[Ahl1938]` Ahlfors (1938) | Ahlfors-Schwarz lemma: $\rho_U(h(z))|h'(z)| \le \rho_{\mathbb{D}}(z)$ and domain monotonicity | Theorem A in Ahlfors (1938) uses curvature $-4$ ($\lambda_{\mathbb{D}}(z) = 1/(1-|z|^2)$, $\Delta\log\lambda \ge 4\lambda^2$); $h : \mathbb{D} \to U$ holomorphic | Rescaled by $\rho = 2\lambda$ to constant curvature $-1$ ($\rho_{\mathbb{D}}(z) = 2/(1-|z|^2)$, $\Delta\log\rho = \rho^2$) uniformly throughout Sections 3, 3.1, and 3.2; $U = f(s_0\mathbb{D})$ is bounded non-empty hence hyperbolic. |
| `[Ahl1938]` / `[Hem1979]` Hempel (1979) | Puncture asymptotic $\rho_{\mathbb{C}\setminus\{q, q'\}}(w) = (1 + o(1))/(|w-q|\log(1/|w-q|))$ as $w \to q$ | Distinct punctures $q \neq q' \in \mathbb{C}$; curvature-$(-1)$ normalization (rescaled by $2$ from curvature $-4$) | Exact match: hyperbolic $\Omega$ omits at least two distinct points; used only in Proposition 1 to bound $\limsup_{w \to \partial V} \phi(w) < 0$. |
| `[BC]` Borel-Caratheodory inequality | $|l_n| s^n \le 2 \max_{|z|=s} \operatorname{Re} h(z)$ for $n \ge 1$ | $h$ holomorphic on $\mathbb{D}$, $h(0) = 0$, $\operatorname{Re} h(z) \le A(s)$ on $|z| = s < 1$ | Exact match (proved inline in Lemma 1A via Poisson/Fourier integration of $A(s) - \operatorname{Re} h \ge 0$). |
| `[Rad1943]` Rademacher (1943) | Upper bound $L \le \Gamma(1/3)\Gamma(5/6)/\Gamma(1/6) \approx 0.543259$ | Universal cover of complement of regular triangular lattice | Used only as historical context and as Positive Control P4 / Negative Control N5 sanity checks (not used in the proof of Theorem 1). |
| `[Yan1995]` Yanagihara (1995) | Historical lower bound $L > 1/2 + 10^{-335}$ | Same class $\mathcal{F}$ | Context only (Table in Section 2). |
| `[W2026b]`, `[Gu2026]`, `[Kaw2026-57b]`, `[NW2026-57b]` | Harmonic-energy method ($F(\rho) = \log\rho - K(\rho^2-1)$) and 2-sector framework | Same normalized hyperbolic domain $\Omega$ and curvature-$(-1)$ metric | All lemmas in Sections 3.1-3.6 are proved completely from scratch here with no external logical dependency on these works. |

---

## 6. Twelve-Item Boundary and Edge-Case Audit Checklist

1. **Exhaustion limit $s_0 \uparrow 1$ (non-strict inequality):** Applying the domain bound $\operatorname{inrad}(\Omega) \ge R$ to $U = f(s_0 \mathbb{D})$ yields $L_f \ge (R/2) s_0$ for all $s_0 \in (0, 1)$, hence $L \ge R/2$ (non-strict). Theorem 1 states $L \ge 523/1000$, never $>$.
2. **Boundary $h = 0$ (antipodal points $p_1 = a, p_2 = -b$):** `h_cuts[0] = 0` is included exactly. At $h = 0$, $\mathcal{A}_U(0) = [0, \pi]$ and $\mathcal{A}_L(0) = [\pi, 2\pi]$ are interior-disjoint, with $\mathcal{S}_U = [0, \pi^{\mathrm{lo}}]$ and $\mathcal{S}_L = [\pi^{\mathrm{hi}} + h_1^{\mathrm{hi}}, (2\pi)^{\mathrm{lo}} - h_1^{\mathrm{hi}}]$.
3. **Upper angular boundary $h = (\pi - \delta_0)/2$:** Layer 1B verifies strictly `2 * htop_lo_g > PI_G[1] - d0_lo_g`, guaranteeing $h_{\mathrm{top}} = 1391/1000 > (\pi - 9/25)/2$.
4. **Lower modulus boundary $a = 1$:** Proposition 1 proves $a \ge 1$ strictly rules out $|p| < 1$. All roots start at $a_0 = 1$, and `C_MIN = 1` matches $a \ge 1$ (enforced by `table.C_MIN >= 1` and `table.DC > 0`) so $|c - r e^{i\phi}|$ is strictly increasing in $c \ge 1$ everywhere.
5. **Upper modulus boundary $b = b_{\max}(R, a, \delta_0)$:** Every node carries an explicit rational clamp `bm` verified live against `bm_lo_s >= bmax_hi_s(R, a0, delta0)`, exploiting strict decrease of $b_{\max}(R, a, \delta_0)$ in $a$. Root `b_top = 219/200` is verified against `bmax_hi_s(R, 1, delta0)`.
6. **Zero test center $y = (0, 0)$:** `prepare_center_s(0, 0, R)` returns `(0, 0, 0, 0)` without calling `atan2(0, 0)`, and `cmax_interval_hi_s` immediately returns `R_hi` whenever `ym_hi == 0`.
7. **Trigonometric quadrant boundaries $k\pi/2$:** `cos_sin_interval_s` takes the fast monotone path ONLY when `qa == qb` AND `a_s > lo_bnd` AND `b_s < hi_bnd` (strictly excluding every interval-enclosure of $k\pi/2$); otherwise it loops over all $k \in [q_a, q_b + 1]$ and inserts $\pm S$ extrema whenever `[kp_lo, kp_hi]` overlaps `[a_s, b_s]`. Table lower bounds on $[0, \pi/2]$ are clamped at $0$.
8. **Radial kernel endpoints $d = 1 - r$ and $d \to 1^-$:** At $d = 1 - r = 7/100$, Condition (1) ($\chi < 1$) and Condition (2) ($F(x^*) > Q(1 - r)$) are verified with outward-rounded guard intervals at scale $G = 2^{84}$. As $d \uparrow 1$, `q_tab` clamps at `0` whenever `d2_hi_g >= G` or `j >= q_tab_n`.
9. **Outside-sector feasibility fallback:** The outside interval $[\text{sec}_R, \text{sec}_L + (2\pi)^{\mathrm{hi}}]$ uses the upper bound `TWO_PI_S[1]`, guaranteeing complete circle coverage with zero angular gaps; any outside sub-bin with $c_{\max} \ge m_{\min}$ emits `base_vec`.
10. **Sharp $M_K = 35$ tail-cancellation boundary:** Lemma 1 requires $7 \times 5 \ge M_K$ for $n \ge 7, j \le 2$ cancellation; Layer 1A enforces both `1 <= M_K <= 35` and `7 * 5 >= M_K`, and Negative Control N7 verifies that `M_K = 36` is immediately rejected.
11. **Degenerate / empty boxes and prune nodes:** `check_node` rejects any node with `not (h0 < h1 and a0 < a1)`, rejects any `"prune"` node if `b0_eff < b1_eff`, and checks strict interiority `lo < mid < hi` for every split midpoint. In `cert_c57b_v2.json`, there are `0` prune nodes and every leaf has strictly positive $b$-width (`min(b1_eff - b0_eff) > 0.0029`).
12. **Independent adversarial cross-checks:** Prior to finalization, independent verification checked: (i) symbolic Lagrange inversion via `sympy`; (ii) 50-to-100-digit `mpmath`/`Decimal` evaluation of Lemma 1 ($\chi$, $F(x^*) - Q(1-r)$, $Q'(d) < 0$ across 1,000 points, $T_0, T_1, T_2$ gaps); (iii) 50-to-80-digit audit of `fast_sin_cos_pt_s`, `cos_sin_interval_s`, and `min_ang_dist_lo_s` across 1,500+ points and boundaries; (iv) 20,000-point random 3D coverage audit over $\mathcal{P}$ (0 uncovered points across 720 leaves); (v) 4096-point quadrature cross-check on 40 sampled leaves (minimum true margin $+0.02092 > 0$, zero counterexamples); and (vi) two independent zero-context adversarial referee audits (analytic proof soundness and code/interval-arithmetic soundness; note that external OpenRouter API calls returned HTTP 403 due to a monthly key spend cap, so independent subagent referees were used instead), with every `[FATAL]`, `[MAJOR]`, `[CITATION]`, and `[MINOR]` finding resolved.

---

## 7. References

- **`[Lan1929]`** E. Landau, *Ueber die Blochsche Konstante und zwei verwandte Weltkonstanten*, Mathematische Zeitschrift **30** (1929), 608-634.
- **`[Ahl1938]`** L. V. Ahlfors, *An extension of Schwarz's lemma*, Transactions of the American Mathematical Society **43** (1938), 359-364 (Theorem A; curvature $-4$ metric rescaled by $\rho = 2\lambda$ to curvature $-1$).
- **`[Rad1943]`** H. Rademacher, *On the Bloch-Landau constant*, American Journal of Mathematics **65** (1943), 387-390.
- **`[Hem1979]`** J. A. Hempel, *The Poincare metric on the twice punctured plane and the theorems of Landau and Schottky*, Journal of the London Mathematical Society (2) **20** (1979), 435-445.
- **`[Yan1995]`** H. Yanagihara, *On the locally univalent Bloch constant*, Journal d'Analyse Mathematique **65** (1995), 1-17 (and *Regions of variability for functions of bounded derivatives*, Kodai Math. J. **28** (2005), 452-462; Landau constant lower bound $L > 1/2 + 10^{-335}$).
- **`[W2026b]`**, **`[Gu2026]`**, **`[Kaw2026-57b]`**, **`[NW2026-57b]`** Entries for Problem $C_{57b}$ (Landau's constant) in T. Tao et al., *Optimization Problems* (`github.com/teorth/optimizationproblems`, `constants/57b.md`, accessed December 2026; including `arXiv:2609.23236`).
