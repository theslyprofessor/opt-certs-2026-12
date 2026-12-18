# Lower Bound Certificate for $C_{59a}$ (Bidisc Bohr Radius $K_2$)

## Theorem

Let $\mathbb{D}^2 := \{z = (z_1, z_2) \in \mathbb{C}^2 : |z_1|, |z_2| < 1\}$ be the unit bidisc, and let $S_2$ be the Schur class of holomorphic functions $f : \mathbb{D}^2 \to \mathbb{D}$ with power series $f(z) = \sum_{\alpha \in \mathbb{N}_0^2} f_\alpha z^\alpha$. The Bohr radius of the bidisc is

$$
K_2 := \sup \Bigl\{ r > 0 : \sum_{\alpha \in \mathbb{N}_0^2} |f_\alpha|\, r^{|\alpha|} \le 1 \text{ for all } f \in S_2 \Bigr\}.
$$

**Main Result.**
$$
K_2 \ge \frac{302825279371}{10^{12}} = 0.302825279371.
$$

This improves the live lower bound on `teorth/optimizationproblems` (`constants/59a.md`, `0.302825278457*` by `[GuptaC59a2026]`, degree 16) by $+9.14 \times 10^{-10}$, narrowing the gap to the live upper bound (`0.3028252794909875948...*` by `[Tir2026-59a]`) from $1.034 \times 10^{-9}$ to $1.20 \times 10^{-10}$ (closing $88.4\%$ of the remaining gap).

## Proof Architecture

The proof extends the truncated Agler-Herglotz SDP and sparse matrix-cube framework of `[AF2026]`, `[Kir2026]`, `[Kaw2026-59a]`, `[NW2026-59b]`, and `[GuptaC59a2026]` to **total degree $K = 20$** ($N = \binom{22}{2} = 231$ monomials) with exact swap symmetry $(z_1, z_2) \leftrightarrow (z_2, z_1)$, exact power-of-two weight majorization, exact integer Gram-residual Cholesky certificates, and Kirschenman rescaling.

### 1. Caratheodory Reduction

By rotating $f$ and $(z_1, z_2)$ without changing $|f_\alpha|$, assume $a := f(0) \in [0, 1)$ and $H_{e_1}, H_{e_2} \ge 0$, where $H := (1 - f)/(1 - a)$ satisfies $H(0) = 1$, $\operatorname{Re} H > 0$ on $\mathbb{D}^2$, and

$$
\sum_{\alpha} |f_\alpha|\, r^{|\alpha|} = a + (1 - a) \sum_{n \ge 1} r^n \|H_n\|_1, \qquad \|H_n\|_1 := \sum_{|\alpha| = n} |H_\alpha|.
$$

It suffices to prove $\sum_{n \ge 1} s^n \|H_n\|_1 < 1$ at $s = 302825279371 / 10^{12}$ for every such $H$.

### 2. Agler Decomposition and Weak Duality at Degree $K = 20$

Applying Agler's representation on $\mathbb{D}^2$ (valid for all $S_2$ by Ando's inequality) to the Cayley transform $g = (H - 1)/(H + 1)$ yields positive semidefinite Gram matrices $G_1, G_2 \succeq 0$ on the index set $I = \{\alpha \in \mathbb{N}_0^2 : |\alpha| \le 20\}$ ($N = 231$) such that

$$
E = (G_1 - J_1 G_1 J_1^*) + (G_2 - J_2 G_2 J_2^*),
$$

where $E[0, 0] = 2$, $E[\alpha, 0] = H_\alpha$, $E[0, \alpha] = \overline{H_\alpha}$ for $\alpha \neq 0$, $E[\alpha, \beta] = 0$ otherwise, and $(J_i)[\alpha, \beta] = \mathbf{1}_{\alpha = \beta + e_i}$. Setting $D_i(Z) := J_i^T Z J_i - Z$, weak duality states that if $Z$ is Hermitian with $Z[0, 0] = -B/2$, $Z[\alpha, 0] = \lambda_\alpha / 2$ ($\alpha \neq 0$), and $D_1(Z) \succeq 0$, $D_2(Z) \succeq 0$, then

$$
\operatorname{Re} \sum_{\alpha \neq 0} \lambda_\alpha \overline{H_\alpha} \le B.
$$

### 3. Swap-Symmetric Sparse Matrix Cube

Let $S$ be the permutation matrix swapping $(\alpha_1, \alpha_2) \leftrightarrow (\alpha_2, \alpha_1)$. Then $S J_1 S = J_2$, so $D_2(S X S) = S D_1(X) S$ for every $X$.

The certificate supplies, at base radius $r_0 = 6056505587 / 20000000000 = 0.30282527935$ and truncation bound $B = 4503599626089511 / 2^{52} = 1152921504278914816 / 2^{60}$:

- A real symmetric, swap-symmetric $231 \times 231$ matrix $Z_0$ ($S Z_0 S = Z_0$) with border $Z_0[0, 0] = -B/2$, $Z_0[e_1, 0] = Z_0[e_2, 0] = r_0 / 2$, and $Z_0[\alpha, 0] = 0$ for $|\alpha| \ge 2$.
- For each of the 228 monomials $m \in I$ with $2 \le |m| \le 20$:
  - A sparse real matrix $Z_m$ with row $0$ identically zero, column $0$ equal to $\frac{1}{2} e_m$, and exact swap equivariance $Z_{\bar{m}} = S Z_m S$.
  - Index subsets $R_{m,1}, C_{m,1} \subset I$ such that $D_1(Z_m)$ vanishes outside $R_{m,1} \times C_{m,1}$ (H3a).
  - Real symmetric matrices $P_{m,1}$ on $R_{m,1}$ and $Q_{m,1}$ on $C_{m,1}$ such that the sparse cube block

$$
C_{m,1} := \begin{pmatrix} P_{m,1} & D_1(Z_m)[R_{m,1}, C_{m,1}] \\ D_1(Z_m)[R_{m,1}, C_{m,1}]^T & Q_{m,1} \end{pmatrix} \succ 0 \qquad \text{(H3b)}.
$$

By swap equivariance $D_2(Z_m) = S D_1(Z_{\bar{m}}) S$, certifying $C_{m,1} \succ 0$ for all 228 monomials simultaneously certifies $C_{m,2} \succ 0$ for all 228 monomials.

- Exact dyadic upper-bound weights $w_d = \lceil 2^{80} r_0^d \rceil / 2^{80} \ge r_0^d$ for $2 \le d \le 20$. Since $P_{m,1} \succ 0$ and $Q_{m,1} \succ 0$ as principal submatrices of $C_{m,1} \succ 0$,

$$
M_1 := D_1(Z_0) - \sum_{2 \le |m| \le 20} r_0^{|m|} \bigl( E_{R_{m,1}} P_{m,1} E_{R_{m,1}}^T + E_{C_{m,1}} Q_{m,1} E_{C_{m,1}}^T \bigr) \succeq \widetilde{M}_1,
$$

where $\widetilde{M}_1$ replaces $r_0^{|m|}$ with $w_{|m|}$. Certifying $\widetilde{M}_1 \succ 0$ (H4) proves $M_1 \succ 0$, and swap symmetry gives $M_2 = S M_1 S \succ 0$. Hence for all unimodular phases $u_m$, $Z(u) := Z_0 + \sum_m r_0^{|m|}(u_m Z_m + \bar{u}_m Z_m^T)$ satisfies $D_1(Z(u)) \succ 0$ and $D_2(Z(u)) \succ 0$, yielding

$$
\sum_{n=1}^{20} r_0^n \|H_n\|_1 \le B = \frac{4503599626089511}{2^{52}} = 0.999999999715564\ldots
$$

### 4. Exact Positive-Definiteness Certification (Zero-Float Gram Residual)

Each of the 229 integer symmetric matrices (228 cube blocks $C_{m,1}$ and 1 main LMI $\widetilde{M}_1$) is certified strictly positive definite without any floating-point arithmetic via an integer witness $(k, t, \mathrm{sh}, L)$ where $\Lambda = \operatorname{diag}(2^{k_i})$ ($k_i \ge 0$), $t \ge 0$, $\mathrm{sh} \ge 0$ is even, and $L$ is lower-triangular integer. The verifier computes in exact Python integers

$$
R := 2^{2t}\, \Lambda A \Lambda - 2^{\mathrm{sh}} L L^T
$$

and verifies strict diagonal dominance $R_{ii} > \sum_{j \neq i} |R_{ij}|$ for every row $i$. By Gershgorin's circle theorem $R \succ 0$; since $2^{\mathrm{sh}} L L^T \succeq 0$, this proves $2^{2t} \Lambda A \Lambda \succ 0$, hence $A \succ 0$.

### 5. Newman Tail and Kirschenman Rescaling

By Caratheodory's coefficient bound on slices and discrete Parseval (Newman's bound), $\|H_n\|_1 \le 2\sqrt{n}$ for all $n \ge 1$. At $r_0 = 6056505587 / 20000000000$:

- Truncation bound: $B = 0.999999999715564\ldots$
- Degree $\ge 21$ tail: $T_{21}(r_0) = 2 \sum_{n \ge 21} \sqrt{n}\, r_0^n \le 1.69124 \times 10^{-10}$ (certified in exact `Fraction` using `math.isqrt` ceilings up to $n = 60$ and $2\sqrt{n} \le n + 1$ for $n \ge 61$).
- Base slack: $1 - B - T_{21}(r_0) \ge 1.1531 \times 10^{-10} > 0$.

Rescaling to $s = 302825279371 / 10^{12} > r_0$ via $a_n s^n = (s/r_0) a_n r_0^n + a_n (s^n - s r_0^{n-1})$ with $a_n = \|H_n\|_1 \le 2\sqrt{n}$ gives

$$
\sum_{n \ge 1} a_n s^n \le \frac{s}{r_0} B + \sum_{n=2}^{20} 2\sqrt{n}\, (s^n - s r_0^{n-1}) + T_{21}(s) < 1,
$$

with exact rational slack $> 2.348 \times 10^{-12}$. Therefore $K_2 \ge 302825279371 / 10^{12} = 0.302825279371$.

## Verification

Run the zero-float, zero-assert, pure-stdlib verifier:

```bash
python3 -W error verify_c59a_lb_v2.py
```

- Runtime: `~0.75 s` for full certificate verification (all 229 exact integer PD blocks + swap checks + exact rational tail/rescaling), `~3.3 s` total including all 8/8 planted-error negative controls.
- AST audit: 0 float literals, 0 `float()` calls, 0 `assert` statements, stdlib imports only.

## Files and Checksums

| File | Size | SHA-256 |
| --- | --- | --- |
| `cert_c59a_lb_v2.json.gz` | 3.82 MB | `375c112bce79bffb876776064887a8997c7ba43f615ac5ba297b8d9775796c2f` |
| `verify_c59a_lb_v2.py` | 18 KB | `538077626a42b26b85babd77e25a9a57d4240247fef207eed7186a0a1082e7c3` |

## References

- `[AF2026]` B. Abi-Farah, truncated Agler-Herglotz SDP / matrix-cube certificate ($K_2 \ge 0.3024$, degree 5).
- `[Kir2026]` W. Kirschenman, degree-10 Agler-Herglotz certificate ($K_2 \ge 4192/13843$) and rescaling observation in `teorth/optimizationproblems#1118`.
- `[Kaw2026-59a]`, `[NW2026-59b]`, `[GuptaC59a2026]` Degree-12, degree-14, and degree-16 sparse matrix-cube certificates on `teorth/optimizationproblems` (`constants/59a.md`).
