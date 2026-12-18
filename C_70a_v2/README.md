# Reverse Brunn-Minkowski Constant (`C_70a`): Self-Contained Upper Bound `C_70 < 1.7419` and Even Slicing `L_sym < 0.29804`

## Result

For Milman's reverse Brunn-Minkowski constant $C_{70} := C_{\mathrm{RBM}}$ on centrally symmetric convex bodies (`teorth/optimizationproblems`, `constants/70a.md`), we prove the self-contained upper bound

$$
C_{70} \le \sqrt{\frac{19}{9}}\exp\!\left(\frac{207661}{1000000} - \frac{1}{38}\right) < \frac{17419}{10000} = 1.7419,
$$

together with the accompanying even slicing constant bound

$$
L_{\mathrm{sym}} \le \sqrt{\frac{19}{36\pi e}}\exp\!\left(\frac{207661}{1000000} - \frac{1}{38}\right) < \frac{29804}{100000} = 0.29804.
$$

Numerically, the certified expressions evaluate to $C_{70} \le 1.74185809\ldots$ and $L_{\mathrm{sym}} \le 0.29803042\ldots$.

### Comparison with Prior Bounds

| Source | Claimed Upper Bound on $C_{70}$ | Even Slicing Input $L_{\mathrm{sym}}$ | Margin of This Work |
| --- | --- | --- | --- |
| Live `constants/70a.md` | $<\infty$ | none | finite explicit bound |
| Open PR `#771` (G. Du) | $< 2.0722^*$ | $\le 0.298138 < 0.2982$ (2D grid + rational pole) | $-0.3303$ ($15.9\%$ lower) |
| Open PR `#1129` (NIGHTFALL) | $< 1.93^*$ ($1.92991$) | $\le 0.3302$ (quadratic $f_0$, $h(r)=\log r + 2r$) | $-0.1880$ ($9.74\%$ lower) |
| PR `#1129` conditional note | $< 1.743$ (conditional on external $L_{\mathrm{sym}}\le 0.2982$) | external | $-0.0011$, unconditionally self-contained |
| **This work (`C_70a_v2`)** | **$< 1.7419$** | **$< 0.29804$** (exact $h^*$, pure quadratic $f_0$, no 2D grid) | new record |

## Proof Overview

The proof combines two elementary components:

1. **Weighted convex lift transfer (Section 1):** For centrally symmetric convex bodies $K, L \subset \mathbb{R}^n$, there exists $u \in \mathrm{GL}_n(\mathbb{R})$ with $|\det u|=1$ such that
   $$
   |u(K)+L|^{1/n} \le \sqrt{4\pi e}\,\max(L_K, L_L)\,\bigl(|K|^{1/n} + |L|^{1/n}\bigr).
   $$
2. **Exact entropy-identity Gaussian transport test (Section 2):** Inside the Kipp-Milman Gaussian transport framework (`arXiv:2611.41211v1`), replacing the lossy test $h(r) = \log r + c r$ (which relies on $r\log r \ge r - 1$, losing $\frac12(r-1)^2$ at first order) with the exact zero-loss test
   $$
   h^*(r) := 1 - \frac{\log r}{r - 1} = \int_0^1 \frac{t(r-1)}{(1-t)+tr}\,dt, \qquad h(r) := h^*(r) + c r,
   $$
   satisfies $(r-1)h^*(r) = (r-1) - \log r$ identically for all $r > 0$. Moreover, its integral representation gives the two-line AM-GM collapse $h^*[r,s] \le (h^*)'(\sqrt{rs})$ for all $r, s > 0$, reducing the full three-variable operator inequality $\phi(a; r, s) \ge (h[r,s])^2$ for a pure quadratic $f_0(r) = 1 + a_1 r + a_2 r^2$ to a single univariate inequality in $u = \sqrt{rs} > 0$. Two elementary rational upper bounds on $u(h^*)'(u)$ reduce global positivity to finite exact-rational polynomial checks (4 Bernstein subintervals on $[0, 1]$ and a single shifted polynomial on $[1, \infty)$).

---

## 1. Weighted Convex Lift Transfer

Let $K, L \subset \mathbb{R}^n$ be centrally symmetric convex bodies. Place each in volume-preserving isotropic position $K' = u_1(K)$, $L' = u_2(L)$ ($|\det u_1| = |\det u_2| = 1$), so that $\mathrm{Cov}(\mathrm{Unif}(K')) = A^2 I_n$ and $\mathrm{Cov}(\mathrm{Unif}(L')) = B^2 I_n$ with $A = |K|^{1/n} L_K$ and $B = |L|^{1/n} L_L$.

**Lemma 1.1 (Second-moment bound for $1/M$-concave densities).** Let $F$ be a probability density on a compact convex body $S \subset \mathbb{R}^n$ with $F > 0$ and $F^{1/M}$ concave on $\mathrm{int}(S)$ ($M > 0$). Put $\kappa_n := |B_2^n|$ and $R := (|S|/\kappa_n)^{1/n}$. Then
$$
\int_S |x|^2 F(x)\,dx \ge R^2 \frac{n(n+1)}{(n+M+1)(n+M+2)}.
$$

*Proof.* Let $F^*(x) = g(|x|)^M$ be the symmetric decreasing rearrangement of $F$ on $B(0, R)$. Comparing superlevel sets $\{F > t\}$ against equal-volume balls centered at the origin gives $\int |x|^2 F \ge \int |x|^2 F^*$. By Brunn-Minkowski, the volume-radius of $\{F^{1/M} > t\}$ is concave and nonincreasing in $t$, so its inverse $g : [0, R) \to (0, \infty)$ is concave and nonincreasing; setting $g(R) = 0$ preserves concavity on $[0, R]$. Hence $r \mapsto g(r)/(1 - r/R)$ is nondecreasing on $[0, R)$. Comparing $F^*$ with the equal-mass cone density $H(x) = c_H (1 - |x|/R)^M$ on $B(0, R)$, the ratio $F^*/H$ is nondecreasing in $|x|$ and $\int (F^* - H) = 0$, so there exists $r_0 \in [0, R]$ with $(|x|^2 - r_0^2)(F^*(x) - H(x)) \ge 0$ a.e. Integrating yields $\int |x|^2 F^* \ge \int |x|^2 H = R^2 B(n+2, M+1)/B(n, M+1) = R^2 \frac{n(n+1)}{(n+M+1)(n+M+2)}$. $\square$

For integers $p, q \ge 1$, let $X$ and $Y$ be independent random vectors on $K'$ and $L'$ with densities proportional to $(1 - \|x\|_{K'})^p$ and $(1 - \|y\|_{L'})^q$. These are the $\mathbb{R}^n$-marginals of uniform laws on the convex lifts $\{(x, z) \in \mathbb{R}^n \times \mathbb{R}^p : \|x\|_{K'} + |z|_2 \le 1\}$ and $\{(y, w) \in \mathbb{R}^n \times \mathbb{R}^q : \|y\|_{L'} + |w|_2 \le 1\}$. Thus $Z = X + Y$ is a linear projection of uniform measure on their convex product, with support $S = K' + L'$ and fiber dimension $M = n + p + q$; by Brunn-Minkowski, its density $F$ has $F^{1/M}$ concave on $\mathrm{int}(S)$.

By radial disintegration of the Minkowski gauge, $\mathbb{E}|X|^2 = n A^2 \frac{(n+1)(n+2)}{(n+p+1)(n+p+2)}$ and $\mathbb{E}|Y|^2 = n B^2 \frac{(n+1)(n+2)}{(n+q+1)(n+q+2)}$. Independence and symmetry ($\mathbb{E}X = \mathbb{E}Y = 0$) give $\mathbb{E}|Z|^2 = \mathbb{E}|X|^2 + \mathbb{E}|Y|^2$. Applying Lemma 1.1 with $M = n + p + q$ and cancelling $n(n+1)$ yields
$$
\frac{|K'+L'|^{2/n}}{\kappa_n^{2/n}(n+2)} \le (2n+p+q+1)(2n+p+q+2)\left[\frac{A^2}{(n+p+1)(n+p+2)} + \frac{B^2}{(n+q+1)(n+q+2)}\right].
$$
Taking $p = \lfloor N A^{2/3}\rfloor$, $q = \lfloor N B^{2/3}\rfloor$ and letting $N \to \infty$ gives
$$
|K'+L'|^{1/n} \le \kappa_n^{1/n}\sqrt{n+2}\,(A^{2/3} + B^{2/3})^{3/2}.
$$
Concavity of $t \mapsto t^{2/3}$ gives $(A^{2/3} + B^{2/3})^{3/2} \le \sqrt{2}(A + B)$. By Gaussian maximum entropy for $\mathrm{Unif}(B_2^n)$ (covariance $\frac{1}{n+2} I_n$), $\kappa_n^{1/n}\sqrt{n+2} \le \sqrt{2\pi e}$. Applying $u_2^{-1}$ (setting $u = u_2^{-1} u_1$, $|\det u|=1$) yields
$$
C_{70} \le \sqrt{4\pi e}\,L_{\mathrm{sym}}. \tag{1.1}
$$

---

## 2. Exact Entropy-Identity Gaussian Transport Bound on $L_{\mathrm{sym}}$

Following Kipp-Milman (`arXiv:2611.41211v1`, Lemma 2.1, eq. (2.8), Appendix A), let $\mu = e^{-V} dx$ be a smooth, centered, even, strictly log-concave probability measure on $\mathbb{R}^n$ with $\alpha I_n \preceq \nabla^2 V \preceq \beta I_n$ ($0 < \alpha \le \beta < \infty$). Let $T = \nabla \varphi$ be the odd Brenier map pushing $\gamma = \mathcal{N}(0, I_n)$ to $\mu$, normalized by linear rescaling of $\mu$ so that $\mathbb{E}\tau = I_n$ where $\tau = dT = \nabla^2 \varphi$ satisfies $m I_n \preceq \tau \preceq M I_n$ ($0 < m \le M < \infty$). Set $v := n^{-1}\mathbb{E}\|\tau - I_n\|_{\mathrm{HS}}^2$.

Define the smooth test functions on $(0, \infty)$:
$$
f_0(r) := 1 + a_1 r + a_2 r^2, \qquad h^*(r) := 1 - \frac{\log r}{r - 1} \;\;(h^*(1) := 0), \qquad h(r) := h^*(r) + c r,
$$
with exact rational parameters
$$
a_1 = \frac{3261}{10000}, \qquad a_2 = \frac{2243}{2500}, \qquad c = \frac{79}{50}.
$$
Testing the transport identity $I_n - \mathscr{L}\tau = P + Q$ ($P \succeq 0$) against $f_0(\tau) \succ 0$, integrating by parts via the cutoff argument of Kipp-Milman Appendix A.1, and discarding $\mathbb{E}\operatorname{tr}(f_0(\tau)P) \ge 0$ gives
$$
\mathbb{E}\operatorname{tr} f_0(\tau) \ge \mathbb{E}\sum_{i,j,k} \phi(r_k; r_i, r_j)\,C_{ijk}^2, \qquad \phi(a; r, s) := \frac{f_0(a)}{rs} + \frac{f_0[r, s]}{a}, \tag{2.1}
$$
where $r_i \in [m, M]$ are the eigenvalues of $\tau$ and $C_{ijk} = \partial_k \tau_{ij}$ in an orthonormal eigenbasis.

### 2.1 Exact 1D Collapse of the Operator Inequality

**Lemma 2.1.** For all $a, r, s > 0$, let $u := \sqrt{rs} > 0$. Then
$$
\phi(a; r, s) \ge \frac{1}{u^2} + \frac{2 a_1}{u} + 3 a_2 \qquad\text{and}\qquad 0 < h^*[r, s] \le (h^*)'(u) = \frac{u\log u - u + 1}{u(u-1)^2}.
$$

*Proof.* For $\phi$, since $a_1, a_2 > 0$ and $r + s \ge 2u$, AM-GM gives
$$
\phi(a; r, s) = \frac{1}{u^2} + a_1\!\left(\frac{a}{u^2} + \frac{1}{a}\right) + a_2\!\left(\frac{a^2}{u^2} + \frac{r+s}{a}\right) \ge \frac{1}{u^2} + \frac{2 a_1}{u} + 3 a_2.
$$
For $h^*$, using $\frac{\log r}{r-1} = \int_0^1 \frac{dt}{(1-t)+tr}$ gives $h^*(r) = \int_0^1 \frac{t(r-1)}{(1-t)+tr}\,dt$, and taking the divided difference under the integral yields
$$
h^*[r, s] = \int_0^1 \frac{t\,dt}{\bigl((1-t)+tr\bigr)\bigl((1-t)+ts\bigr)}.
$$
Since $((1-t)+tr)((1-t)+ts) = (1-t)^2 + t(1-t)(r+s) + t^2 rs \ge ((1-t)+tu)^2$ for every $t \in [0, 1]$,
$$
0 < h^*[r, s] \le \int_0^1 \frac{t\,dt}{\bigl((1-t)+tu\bigr)^2} = (h^*)'(u). \quad \square
$$

### 2.2 Elementary Rational Upper Bounds on $u (h^*)'(u)$

Write $u = t^2$ with $t > 0$, so $u(h^*)'(u) = \frac{2t^2\log t - t^2 + 1}{(t^2-1)^2}$ (extended by $\frac12$ at $t=1$).

**Lemma 2.2.**
1. For all $0 < t \le 1$, $t^2 (h^*)'(t^2) \le \dfrac{5t + 1}{(t+1)(t^2 + 4t + 1)}$.
2. For all $t \ge 1$, $t^2 (h^*)'(t^2) \le \dfrac{1}{t+1}$.

*Proof.*
1. Put $\phi_L(t) := \frac{6(t^2-1)}{t^2+4t+1} - 2\log t$. Direct differentiation gives $\phi_L'(t) = -\frac{2(t-1)^4}{t(t^2+4t+1)^2} \le 0$. Since $\phi_L(1) = 0$, we have $2\log t \le \frac{6(t^2-1)}{t^2+4t+1}$ on $(0, 1]$. Hence for $t \in (0, 1)$,
   $$
   2t^2\log t - (t^2-1) \le (t^2-1)\frac{5t^2-4t-1}{t^2+4t+1} = \frac{(t-1)^2(t+1)(5t+1)}{t^2+4t+1};
   $$
   dividing by $(t^2-1)^2 = (t-1)^2(t+1)^2$ yields (1), with equality $\frac12$ at $t=1$.
2. Put $\psi_R(t) := t - t^{-1} - 2\log t$. Then $\psi_R'(t) = (t-1)^2/t^2 \ge 0$ and $\psi_R(1) = 0$, so $2\log t \le t - t^{-1}$ for $t \ge 1$. Thus $2t^2\log t - (t^2-1) \le t^3 - t^2 - t + 1 = (t-1)^2(t+1)$; dividing by $(t^2-1)^2$ yields (2), with equality $\frac12$ at $t=1$. $\square$

Multiplying $\frac{1}{u^2} + \frac{2a_1}{u} + 3a_2 \ge ((h^*)'(u) + c)^2$ by $u^2 = t^4$ and clearing denominators via Lemma 2.2 reduces $\phi(a; r, s) \ge h[r, s]^2$ for all $a, r, s > 0$ to two univariate polynomial inequalities:
- On $t \in (0, 1]$, with $D_L(t) = (t+1)(t^2+4t+1)$:
  $$
  P_L(t) := (1 + 2a_1 t^2 + 3a_2 t^4) D_L(t)^2 - \bigl(5t + 1 + c t^2 D_L(t)\bigr)^2 \ge 0.
  $$
  Here $P_L(0) = P_L'(0) = 0$, so $P_L(t) = t^2 Q_L(t)$ with $\deg Q_L = 8$. The verifier `verify_c70a_v2.py` certifies in exact `Fraction` arithmetic that all Bernstein coefficients of $Q_L$ are strictly positive on each of the 4 subintervals $[0, \frac34]$, $[\frac34, \frac78]$, $[\frac78, \frac{15}{16}]$, $[\frac{15}{16}, 1]$.
- On $t \in [1, \infty)$, with $t = 1 + s$ ($s \ge 0$):
  $$
  P_R(1+s) := (1 + 2a_1 t^2 + 3a_2 t^4)(t+1)^2 - \bigl(1 + c t^2(t+1)\bigr)^2 = \sum_{k=0}^6 r_k s^k \ge 0.
  $$
  The verifier certifies in exact `Fraction` arithmetic that $r_0 > 0$, $r_2 > 0$, $r_1^2 - 4 r_0 r_2 < 0$ (positive-definite quadratic block), and $r_3, r_4, r_5, r_6 > 0$.

### 2.3 Exact Entropy Envelope and Final Bounds

By (2.1) and the certified inequality $\phi(a; r, s) \ge h[r,s]^2$, we have $\mathbb{E}|\nabla h(\tau)|^2 \le \mathbb{E}\operatorname{tr} f_0(\tau) = n(1 + a_1 + a_2 + a_2 v)$. Since $h(\tau)$ is even and $h' \in L^\infty([m, M])$, the even Gaussian Poincare inequality (constant $1/2$) gives
$$
\frac{1}{n}\mathbb{E}\|h(\tau) - \mathbb{E}h(\tau)\|_{\mathrm{HS}}^2 \le A_0 + A_1 v, \qquad A_0 := \frac{1 + a_1 + a_2}{2}, \quad A_1 := \frac{a_2}{2}.
$$
Now use the **exact algebraic identity** $(r - 1)h^*(r) = (r - 1) - \log r$ together with $\mathbb{E}(\tau - I_n) = 0$ and Cauchy-Schwarz:
$$
-\frac{1}{n}\mathbb{E}\log\det\tau = \frac{1}{n}\mathbb{E}\operatorname{tr}\bigl[(\tau - I_n)h^*(\tau)\bigr] = \frac{1}{n}\mathbb{E}\operatorname{tr}\bigl[(\tau - I_n)(h(\tau) - \mathbb{E}h(\tau))\bigr] - c v \le \sqrt{v(A_0 + A_1 v)} - c v.
$$
As in Kipp-Milman Section 4.1, $T(z) - z$ is odd and orthogonal to linear Gaussian modes, so its Hermite expansion starts at degree $\ge 3$, giving $n^{-1}\mathbb{E}|T(Z) - Z|^2 \le v/3$ and $n^{-1}\log\det\mathrm{Cov}(\mu) \le \log(1 + v/3)$. By the change-of-variables entropy identity,
$$
\frac{1}{n}\mathcal{H}(\mu) \ge \frac{1}{2}\log(2\pi e) - \left[\sqrt{v(A_0 + A_1 v)} - c v + \frac{1}{2}\log\!\left(1 + \frac{v}{3}\right)\right].
$$
Set $v_0 = \frac16$, $d_0 = c - \frac{1}{2(3+v_0)} = \frac{1351}{950}$, and $j_0 = \frac{207661}{1000000}$. The verifier certifies in exact rational arithmetic that $d_0^2 - A_1 > 0$ and $(2 j_0 d_0 - A_0)^2 - 4(d_0^2 - A_1) j_0^2 < 0$, so $\sqrt{v(A_0 + A_1 v)} \le j_0 + d_0 v$ for all $v \ge 0$. Combining with the concave tangent bound $\frac12\log(1 + v/3) \le \frac12\log(1 + v_0/3) + \frac{v - v_0}{2(3+v_0)}$ cancels the linear $v$-term identically, giving
$$
\frac{1}{n}\mathcal{H}(\mu) \ge \frac{1}{2}\log(2\pi e) - \frac{1}{2}\log\!\left(\frac{19}{18}\right) - \left(j_0 - \frac{1}{38}\right).
$$
Approximation of any centrally symmetric convex body by smooth strictly log-concave even laws (Kipp-Milman Appendix A) passes this bound to all centrally symmetric convex bodies, yielding $L_{\mathrm{sym}} \le \sqrt{\frac{19}{36\pi e}}\exp(j_0 - \frac{1}{38}) < 0.29804$ and, by (1.1), $C_{70} \le \sqrt{\frac{19}{9}}\exp(j_0 - \frac{1}{38}) < 1.7419$.

---

## Verification

Run the standalone zero-float exact rational verifier (Python 3 stdlib only, zero `assert` statements, zero float literals or `float()` calls):

```bash
python3 -W error verify_c70a_v2.py
```

The verifier checks:
1. Strict positivity of all Bernstein coefficients of $P_L(t)/t^2$ on the 4-segment contiguous partition of $[0, 1]$.
2. Strict positivity of $P_R(1+s)$ for all $s \ge 0$ (negative discriminant on degree 0-2 block, positive degree 3-6 coefficients).
3. Exact linear $v$-term cancellation and negative quadratic discriminant for the entropy envelope.
4. Exact rational endpoint inequalities $C_{70}^2 < (17419/10000)^2$ and $L_{\mathrm{sym}}^2 < (29804/100000)^2$ using exact Taylor enclosures for $\exp$ and Machin's formula for $\pi$.
5. 36 exact beta-moment identities for Lemma 1.1.
6. 8/8 planted-error negative controls (tightened $C_{70}$ target, tightened $L_{\mathrm{sym}}$ target, decreased $a_1$, decreased $a_2$, decreased $j_0$, perturbed $d_0$, partition gap, corrupted beta-moment), all of which are rejected for their exact intended failure reasons.
