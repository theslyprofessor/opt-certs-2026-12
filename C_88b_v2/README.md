# C_88b (v2): Exponent for Bounded Gaps Between Many Primes

## Certified Upper Bound

$$C_{88b} := \limsup_{m \to \infty} \frac{\log H_m}{m} \le \frac{38072357059437}{10^{13}} = 3.8072357059437$$

Exact verified two-sided enclosure of the Stadlmann (2025) Section 4 limit at $\omega = \frac{1}{79} - 10^{-16}$:
$$3.8072357059436591\dots \le \frac{2}{\theta (1 - c_1)} \le 3.8072357059436892\dots < 3.8072357059437.$$

## Comparison vs Prior Bounds

| Bound | Source | Method | Gain of v2 |
| --- | --- | --- | --- |
| `3.8075` | [Sta25] (live record) | $\omega = 0.01265$, $c_1 \le 1.03 \times 10^{-5}$ | `0.0002642940563` |
| `3.80723573` | PR #1098 (our v1) | $\omega = 1/79 - 10^{-9}$, exact 4-simplex volume + vertex max | `0.0000000240563` |
| `3.807235706074` | PR #1117 (d3lefts) | PR #1098 + 256 simplex subdivisions | `0.0000000001303` |
| **`3.8072357059437`** | **C_88b v2 (this work)** | $\omega = 1/79 - 10^{-16}$, exact degree-10 Neumann-series Dirichlet integration on $S_5(a)$ | **(pins exact floor to 14 digits)** |

## Mathematical Summary

Using only the published equidistribution theorems cited in Stadlmann (2025, Advances in Mathematics 468, Paper No. 110190, arXiv:2309.00425) Section 4:
1. **Type I**: Baker and Irving (2017, arXiv:1505.01815), Lemma 5.
2. **Type I/II**: Stadlmann (2025, arXiv:2309.00425), Proposition 1.
3. **Type III**: Polymath (2014, arXiv:1407.4897), Theorem 2.8(v).
4. **Harman sieve and Maynard-Tao link**: Baker and Weingartner (2014) Lemma 14 and Baker and Irving (2017) Lemma 1 (Stadlmann Lemma 2).

### Key Refinements

1. **Sharp $\omega$ threshold**:
   Set $\omega = \frac{1}{79} - 10^{-16} = \frac{9999999999999921}{790000000000000000}$ and $\delta = 10^{-22}$. All 25 inequalities in Lemmas 18, 19, 20, 21, and 22 hold with strict exact rational margins, raising $\theta = \frac{1}{2} + 2\omega = 0.5253164556962023\dots$.

2. **Exact 4-simplex closure of the 5-prime loss $c_1$**:
   In Lemma 21 (multiplicity 4) and Lemma 22 (multiplicity 20; total multiplicity 24 verified over all $5! = 120$ permutations), enforcing all Type II subset-sum exclusions reduces the discarded 5-prime tuples to 24 copies of the 4-simplex
   $$S_5(a) = \left\{ x_1 \ge x_2 \ge x_3 \ge x_4 \ge x_5, \ \sum_{i=1}^5 x_i = 1, \ x_1 + x_2 \le a \right\},$$
   whose 5 vertices and exact volume $\operatorname{Vol}_4(S_5(a)) = \frac{(5a-2)^4}{17280}$ are computed independently via exact `Fraction` Gaussian elimination and determinant.

3. **Exact degree-10 Neumann-series Dirichlet integration on $S_5(a)$**:
   Rather than bounding $\frac{1}{x_1 x_2 x_3 x_4 x_5}$ by its vertex maximum (PR #1098) or subdividing $S_5(a)$ into sub-simplices (PR #1117), write $P(x) := 5^5 x_1 x_2 x_3 x_4 x_5$ and $t(x) := 1 - P(x)$.
   - By AM-GM, $t(x) \ge 0$ on $S_5(a)$.
   - By convexity of $f(x) = (x_1 x_2 x_3 x_4 x_5)^{-1} = \exp(-\sum \log x_i)$ on $\mathbb{R}_{>0}^5$, its maximum on $S_5(a)$ is attained at the vertex $(a/2, a/2, a/2, a/2, 1-2a)$, giving $0 \le t(x) \le t_{\max} := 1 - \frac{3125 a^4(1-2a)}{16} \approx 0.001643 < 1$.
   - Using the exact identity $\frac{1}{1-t} = 1 + t + t^2 + \frac{t^3}{1-t} = 3 - 3P + P^2 + \frac{t^3}{1-t}$ for $t \in [0, t_{\max}]$, we integrate $P$ (degree 5) and $P^2$ (degree 10) **exactly** in barycentric coordinates $(\lambda_0, \dots, \lambda_4)$ via the Dirichlet simplex integral formula
     $$\frac{1}{\operatorname{Vol}_4(\Delta_4)} \int_{\Delta_4} \prod_{k=0}^4 \lambda_k^{e_k} \, d\lambda = \frac{4! \prod_{k=0}^4 e_k!}{\left(4 + \sum_{k=0}^4 e_k\right)!}.$$
   - The remainder $\frac{t_{\max}^3}{1 - t_{\max}} \approx 4.44 \times 10^{-9}$ contributes only $3.0 \times 10^{-14}$ to $\frac{2}{\theta(1-c_1)}$, pinning the exact Stadlmann Section 4 limit to 14 digits (`[3.8072357059436591, 3.8072357059436892]`) in ~0.26 seconds with zero subdivisions.

### Why `3.807235705943659...` is the Exact Floor of Stadlmann (2025) Section 4

- Pushing $\omega > 1/79$ breaks Lemma 20 (where $1 - 32\omega = \frac{5}{9} + \frac{28}{9}\omega$ meet), causing $\Gamma^{(3)}$ (integral $\approx 0.152$) to fail Type III coverage.
- At $\omega = 1/79$, the Harman sieve linear constraints on primes, 2-primes ($\alpha_1 > 1-a$), 3-primes ($\alpha_1 > 1-a$ and $R_3$), and 4-primes ($R_4$) uniquely force the multiplicity $1 - 5 + 10 - 30 = -24$ on $S_5(a)$.
- Hence no further simplex subdivision of $S_5(a)$ can improve on `3.807235705943659...`; improving $C_{88b}$ further requires new equidistribution input beyond Stadlmann Proposition 1 or Polymath Theorem 2.8(v).

## Verification

```bash
python3 -W error verify_c88b_v2.py
```

- Pure stdlib Python 3, exact `int` / `fractions.Fraction` arithmetic.
- AST self-audit: `0` float literals, `0` `float()` calls, `0` banned imports (`math`, `cmath`, `numpy`, `scipy`, `mpmath`, `decimal`), `0` `assert` statements.
- `10/10` planted-error negative controls rejected.
- Runtime: ~0.26s.

## SHA-256 Checksums

- `verify_c88b_v2.py`: `cbb7122ae7c4c5b42f32fc19f0cc5f971367cbc731aa2cb14a9e0f488fc5793c`
- `witness_c88b_v2.json`: `4c5a3519fdffccc8226b1986a053d903854d34fdae597a3949a5f070f26e2fcf`
