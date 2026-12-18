# Reciprocal Fourier Extremal Constant at A = 4: Primal Upper Bound (`C_97a < 0.85105111965443898551851917317796632`)

Standalone pure-Python 3 standard-library zero-float certificate and verifier proving the unconditional primal lower bound on the Carneiro, Milinovich, and Soundararajan Fourier extremal constant at $A = 4$:

$$\mathcal{C}^{+}(4) = \sup_{\substack{G \ne 0 \\ G \text{ even, real, continuous} \\ G \in L^{1}(\mathbb{R})}} \frac{G(0) - 4 \int_{|t|>1} (\widehat{G}(t))_{+}\, dt}{\|G\|_{1}} > 1.17501754818916195772797889103914466$$

and hence the sharpened upper bound on the reciprocal constant $C_{97a} = 1 / \mathcal{C}^{+}(4)$ (`teorth/optimizationproblems` constant `97a`):

$$C_{97a} < \frac{85105111965443898551851917317796632}{10^{35}} = 0.85105111965443898551851917317796632.$$

## Comparison to Prior Bounds

| Reference | Upper bound on $C_{97a}$ | Lower bound on $\mathcal{C}^{+}(4)$ | Improvement of this certificate |
| --- | --- | --- | --- |
| `[BR2026]` | $0.851127036596$ | $1.174912741\ldots$ | $-7.5917 \times 10^{-5}$ |
| `[Malko2026]` | $< 0.851051124384193$ | $> 1.175017541660\ldots$ | $-4.7298 \times 10^{-9}$ |
| Live `[Abd2026c]` (degree $290$) | $< 0.85105111965443898551934756$ | $> 1.175017548189161957726835168605$ | $-8.2845 \times 10^{-22}$ on $C_{97a}$ ($+1.1437 \times 10^{-21}$ on $\mathcal{C}^{+}(4)$) |
| **This certificate (`C_97a_ub_v2`, degree $310$)** | **$< 0.85105111965443898551851917317796632$** | **$> 1.17501754818916195772797889103914466$** | **Certified enclosure width $9 \times 10^{-42}$** |

Note: No open pull requests on `teorth/optimizationproblems` target the upper bound of `97a` (open PR #1039 targets the lower bound). The certified enclosure on this witness is:
- $\|G\|_{1} \in [0.781263058513432589149509692567646744443389,\; 0.781263058513432589149509692567646744443389]$,
- $4 \int_{|t|>1} (\widehat{G}(t))_{+}\, dt \in [0.082002196494780664385302281339372632515694,\; 0.082002196494780664385302281339372632515700]$,
- $\mathcal{C}^{+}(4) \ge J(G) \in [1.175017548189161957727978891039144666416911,\; 1.175017548189161957727978891039144666416920]$,
- $C_{97a} \le 1 / J(G) \le 0.851051119654438985518519173177966313548268$.

## Mathematical Construction

Let $c = 9/5$ and $N = 310$. We define an even, real, Schwartz test function directly in the generalized Laguerre-Gaussian basis with exact rational coefficients $d_m = D_m / 10^{40} \in \mathbb{Q}$ ($m = 0, \dots, N$):

$$G(x) = e^{-c x^2} P(2 c x^2), \qquad P(s) = \sum_{m=0}^{N} d_m L_m^{(-1/2)}(s).$$

### 1. Exact Fourier Transform Identity

Using $H_{2m}(u) = (-1)^m 2^{2m} m! L_m^{(-1/2)}(u^2)$ and the Hermite-Gaussian Fourier eigenfunction identity $\int_{\mathbb{R}} H_{2m}(\sqrt{2c}\, x) e^{-c x^2} e^{-2\pi i x t}\, dx = \sqrt{\pi/c}\, (-1)^m H_{2m}(\sqrt{2/c}\, \pi t) e^{-\pi^2 t^2/c}$, the Fourier transform of $G$ is given in exact closed form by flipping the sign of odd-index Laguerre coefficients:

$$\widehat{G}(t) = \sqrt{\frac{\pi}{c}}\, e^{-\pi^2 t^2/c} \widetilde{P}\!\left(\frac{2 \pi^2 t^2}{c}\right), \qquad \widetilde{P}(s) = \sum_{m=0}^{N} (-1)^m d_m L_m^{(-1/2)}(s).$$

With $u = \sqrt{2c}\, x$, $g(u) = P(u^2) e^{-u^2/2}$, $\tilde{g}(u) = \widetilde{P}(u^2) e^{-u^2/2}$, and $u_1 = \sqrt{2/c}\, \pi$ (so $s_1 = u_1^2 = 2\pi^2/c$), we have:

$$\|G\|_{1} = \sqrt{\frac{2}{c}} \int_{0}^{\infty} |g(u)|\, du, \qquad 4 \int_{|t|>1} (\widehat{G}(t))_{+}\, dt = \frac{4\sqrt{2}}{\sqrt{\pi}} \int_{u_1}^{\infty} (\tilde{g}(u))_{+}\, du.$$

### 2. Exact Closed-Form Antiderivative and ODE Check

From the derivative identity $\frac{d}{du}\bigl[u L_{k}^{(1/2)}(u^2) e^{-u^2/2}\bigr] = (k+1) L_{k+1}^{(-1/2)}(u^2) e^{-u^2/2} + (k + \tfrac{1}{2}) L_{k}^{(-1/2)}(u^2) e^{-u^2/2}$, the antiderivative $F_g(u) = \int_0^u g(v)\, dv$ has exact rational representation

$$F_g(u) = C_0 \sqrt{\frac{\pi}{2}} \operatorname{erf}\!\left(\frac{u}{\sqrt{2}}\right) + u e^{-u^2/2} \sum_{k=0}^{N-1} e_k L_k^{(1/2)}(u^2), \qquad F_g(\infty) = C_0 \sqrt{\frac{\pi}{2}},$$

and analogously for $F_{\tilde{g}}(u)$. The verifier computes $(C_0, e_0, \dots, e_{N-1})$ in exact `Fraction` arithmetic and independently verifies all $N+1$ algebraic ODE identities $F_g'(u) \equiv g(u)$ and $F_{\tilde{g}}'(u) \equiv \tilde{g}(u)$.

### 3. Complete Complex Root Certification via Smith-Gershgorin

Because the leading term of $L_m^{(-1/2)}(s)$ is $(-1)^m s^m / m!$, the leading coefficients of $P$ and $\widetilde{P}$ are $c_N = (-1)^N d_N / N!$ and $\tilde{c}_N = d_N / N!$. For $N$ distinct approximate roots $\zeta_1, \dots, \zeta_N \in \mathbb{C}$, the Lagrange interpolation identity gives

$$\frac{P(z)}{c_N \prod_{j=1}^N (z - \zeta_j)} = 1 + \sum_{i=1}^{N} \frac{w_i}{z - \zeta_i}, \qquad w_i = \frac{P(\zeta_i)}{c_N \prod_{j \ne i} (\zeta_i - \zeta_j)}.$$

By the Smith-Gershgorin theorem, every root of $P$ lies in the union of closed disks $D_i = \{z \in \mathbb{C} : |z - \zeta_i| \le N |w_i|\}$, and any disk $D_i$ disjoint from all other $D_j$ contains a unique simple root of $P$. For real $P$, a disjoint disk centered on $\mathbb{R}$ is symmetric under conjugation and therefore contains a unique simple real root.

Using 1280-bit fixed-point integer ball arithmetic on the 3-term Laguerre recurrence, `verify_c97a_ub_v2.py` certifies all 310 complex roots of $P(s)$ (157 simple positive real roots, 3 simple negative real roots, 75 non-real complex conjugate pairs) and all 310 complex roots of $\widetilde{P}(s)$ (153 simple positive real roots all strictly above $s_1$, 1 simple negative real root, 78 non-real complex conjugate pairs), with maximum Smith-Gershgorin disk radius $\le 2^{-195} < 2 \times 10^{-59}$. Because $\widetilde{P}(s)$ has no roots in $[0, s_1]$ and $\widetilde{P}(0) > 0$ in exact `Fraction` arithmetic, $\widetilde{P}(s_1) > 0$ unconditionally.

### 4. Exact-Arithmetic Integral Enclosures

With all positive sign changes of $g$ and $\tilde{g}$ certified simple and exhaustive, the integrals reduce to alternating sums of $F_g$ and $F_{\tilde{g}}$ at the root enclosures (plus $F_g(\infty)$, $F_{\tilde{g}}(u_1)$, and $F_{\tilde{g}}(\infty)$). Each antiderivative evaluation uses 1536-bit Laguerre-recurrence ball arithmetic, exact Machin $\pi$ and $\ln 2$ brackets, scaled integer $\exp$, positive-series and enveloping asymptotic $\operatorname{erf}/\operatorname{erfc}$ enclosures, and a rigorous Mean Value Theorem remainder bounded via the certified root factorization of $P$ and $\widetilde{P}$.

## Reproduction

```bash
python3 -O -I -W error verify_c97a_ub_v2.py
```

- Pure Python 3 standard library only (`ast`, `fractions`, `hashlib`, `json`, `os`, `sys`, `time`).
- Self-AST audit enforces zero float literals, zero `float()` calls, zero `assert` statements, zero `math` imports, and zero `/` true-division operators.
- Primary verification completes in ~3.7s; full run including 8/8 planted-error negative controls completes in ~15s.

## Files

- `certificate_c97a_ub_v2.json` (53,416 bytes): Exact rational Laguerre coefficients $D_m / 10^{40}$ ($N = 310$, $c = 9/5$), approximate complex root centers for Smith-Gershgorin certification, and claimed exact rational bounds.
- `verify_c97a_ub_v2.py`: Standalone zero-float pure-stdlib verifier with self-AST audit and 8/8 planted-error negative controls.
- `SHA256SUMS`: SHA-256 checksums for the certificate and verifier.
