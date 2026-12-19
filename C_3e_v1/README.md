# New Lower Bound for $C_{3e}$: $C_{3e} > 1.272558363897332129$

## Result

For finite non-empty sets $A \subset \mathbb{Z}$, the unnormalized single-set sum-difference exponent is
$$C_{3e} = \sup_{A} \frac{\log |A - A|}{\log |A + A|}.$$

We certify an explicit finite integer set $A_N \subset \mathbb{Z}$ achieving
$$C_{3e} > \frac{1272558363897332129}{10^{18}} = 1.272558363897332129.$$

### Comparison vs Previous Records

| Record | Bound | Construction | Delta vs Previous |
| ------ | ----- | ------------ | ----------------- |
| `[O2026b]` | `1.2725583638973` | 1st-level $(71, 72)$, $B=13104$, $N=10^{24}$ | baseline |
| `[Ali2026-3e]` | `1.2725583638973314*` | 1st-level $(71, 72)$, $U=200$, $N=10^{30}$ | `+3.14e-14` |
| `[Tir2026-3e]` | `1.2725583638973319*` | 2-var 2nd-level $(14035, 14036)$, $U=220$, $N=10^{30}$ | `+5.00e-16` |
| `[See2026-3ae]` | `1.272558363897332011*` | 2-var resonant 2nd-level $(13963, 13968)$, $U=220$, $n=10^{21}$ | `+1.11e-16` |
| **This work (`C_3e_v1`)** | **`1.272558363897332129`** | **32-var resonant large-gap geometric chain $(14149, 14184)$, $U=230$, $N=10^{225}$** | **`+1.18e-16`** |

This strictly improves the live record `[See2026-3ae]` (`1.272558363897332011*`) by `+1.18 x 10^-16` (advancing the 16th decimal digit from `...20` to `...21` and on to `...2129`), and strictly exceeds the entire 2-variable 2nd-level ceiling (`1.27255836389733201143...`, confirmed rejected by negative control `NC8`).

## Construction: $L$-Variable Resonant Large-Gap 2nd-Level Geometric Chain

1. **Base semigroup alphabet:** Let $U = 230$ and $S_0 = \langle 4, 5 \rangle \cap [0, U] = [0, 230] \setminus \{1, 2, 3, 6, 7, 11\}$, with $|S_0| = 225$.
2. **1st-level 2-variable projection ($M_1$):** With $(a_1, b_1) = (71, 72)$ and integer weights $(w_1, w_2) = (16081466450610438, 16088727277398987)$, set
   $$M_1 = \{ 71 s + 72 t : s, t \in S_0 \} \subset [0, 32890],$$
   with digit cost $c_1(x) = \min \{ w_1 s + w_2 t : s, t \in S_0,\; 71 s + 72 t = x \}$.
3. **$L$-variable resonant large-gap geometric chain ($M_2^{(L)}$):** Choose $L = 32$ and coprime $(A, B) = (14149, 14184)$ with gap $s = B - A = 35$:
   $$B = 197 \cdot 72 = 0 \cdot 71 + 197 \cdot 72, \qquad A = 35 \cdot 71 + 162 \cdot 72 = B - 35.$$
   Project $M_1^L \to \mathbb{Z}$ via the geometric chain:
   $$M_2^{(L)} = \left\{ \sum_{i=0}^{L-1} A^{L-1-i} B^i x_i : x_0, \dots, x_{L-1} \in M_1 \right\} \subset [0, B_{L,\max}],$$
   with digit cost $c_L(m) = \min \{ \sum_{i=0}^{L-1} c_1(x_i) : \sum_{i=0}^{L-1} A^{L-1-i} B^i x_i = m \}$.

   **Why the large-gap geometric chain beats every 2-variable 2nd-level projection:**
   - A 2-variable projection $A x + B y$ yields 1 collision link per 2 coordinates ($0.5$ links per $M_1$-coordinate). An $L$-variable geometric chain yields $L - 1$ adjacent collision links $v^{(j)} = (0, \dots, -B, A, \dots, 0)$ per $L$ coordinates ($\frac{L-1}{L} = \frac{31}{32} = 0.96875$ links per coordinate, nearly $2\times$ the link density).
   - Chaining the small-gap `[See2026-3ae]` pair $(13963, 13968)$ ($s = 5$) fails (verified by `NC6`) because the combined kernel vector $v^{(j)} + v^{(j+1)} = (0, \dots, -B, -5, A, \dots, 0)$ has a small middle shift $-5$ in $D_1$, creating a large extra difference collision.
   - Choosing $s = B - A = 35$ (the unique coprime-to-$72$ midpoint of $[1, 71]$) maximizes $\kappa_1(-s)$ in $D_1$ ($\kappa_1(-35) = 35(w_1 + w_2)$), suppressing $v^{(j)} + v^{(j+1)}$ by $18\times$ and higher-order combined vectors by $18^{k-1}\times$, while preserving the zero $s$-shift of $B = 197 \cdot 72$ and keeping $c_1(B) - c_1(A) = 35(w_2 - w_1) > 0$.
4. **Carry-free embedding into $\mathbb{Z}$:** Let $Q = 2 B_{L,\max} + 1$ (136 digits) and $N = 10^{225}$. The base-$Q$ map $\Phi(a) = \sum_{i=0}^{N-1} a_i Q^i$ on $(M_2^{(L)})^N$ is a Freiman 2-isomorphism on both sums and differences.

## Proof Outline (Verified Without Floats)

Let $\tau = 10^{-17}$, $R = 1272558363897332129 / 10^{18}$, and $\tau_D = R \tau$.

1. **Exact kernel basis:** Since $\gcd(A, B) = 1$, induction on $L$ shows $\Lambda_L = \ker(A^{L-1}, A^{L-2} B, \dots, B^{L-1}) = \bigoplus_{j=1}^{L-1} \mathbb{Z} v^{(j)}$, with coordinates $u_i = k_i A - k_{i+1} B$ ($k_0 = k_L = 0$). Any $u \in \Lambda_L \cap [-D, D]^L$ ($D = \operatorname{diam}(D_1)$) satisfies exact telescoping bounds $|k_j| \le \min\big(\lfloor D (B^j - A^j)/(B^j(B - A))\rfloor,\; \lfloor D(B^{L-j} - A^{L-j})/(A^{L-j}(B - A))\rfloor\big)$ (max $|k_j| = 72$ at $L = 32$).
2. **Rigorous upper bound on $Z_{S2}^{(L)}$:** For each $j = 1, \dots, L - 1$, let $\mathcal{L}_j = \{x \in S_1^L : x + v^{(j)} \in S_1^L,\; c(x + v^{(j)}) < c(x)\}$. Every equivalence class has a minimum-cost representative outside $\bigcup_j \mathcal{L}_j$. By Bonferroni and the fact that every $x \in \mathcal{L}_i \cap \mathcal{L}_j$ ($i < j$) has two distinct coordinates $x_{i-1} - B \in S_1$ and $x_{j-1} - B \in S_1$:
   $$Z_{S2}^{(L)} \le Z_{S1}^L \left(1 - \frac{(L - 1) dS_2}{Z_{S1}^2} + \binom{L - 1}{2} \frac{S_{\ge B}^2}{Z_{S1}^2}\right).$$
3. **Rigorous lower bound on $Z_{D2}^{(L)}$:** By the pairwise-minimum union bound across all equivalence classes:
   $$Z_{D2}^{(L)} \ge Z_{D1}^L - \frac{1}{2} \sum_{u \in \Lambda_L \setminus \{0\}} \sum_{x \in D_1^L : x + u \in D_1^L} \min(w(x), w(x + u)).$$
   We bound:
   - the $L - 1$ pairs $\pm v^{(j)}$ by exact 2D `diff_layer_2d_hi`;
   - the $L - 2$ pairs $\pm (v^{(j)} + v^{(j+1)})$ and $L - 3$ pairs $\pm (v^{(j)} + v^{(j+1)} + v^{(j+2)})$ by the unconditional partition inequality $\sum \min(a, b) \le \sum_P a + \sum_{\neg P} b$;
   - **all remaining** $u \in \Lambda_L \cap [-D, D]^L$ via $\min(a, b) \le \sqrt{a b}$ summed exhaustively by a 10-state zero-subtraction transfer-matrix DP over `[-k_bounds[j], k_bounds[j]]`.
4. **Finite-$N$ set $A_N$:** Symmetric floored counts $n_d = \lfloor N p_d \rfloor$ ($d \ne 0$) and $n_0 = N - \sum_{d \ne 0} n_d$ with Robbins-Stirling and Chernoff bounds cancel $2 R \tau L_{\text{budget}}$ identically and yield
   $$\log |A_N - A_N| - R \log |A_N + A_N| \ge N \big(\log Z_{D2}^{(L)} - R \log Z_{S2}^{(L)}\big) - K \left(\log 3 + \frac{1}{2} \log N + Z_{D1}^L\right) > 0.$$

## Verification

Run the standalone, zero-dependency, zero-float, zero-assert Python 3 verifier:

```bash
python3 -W error verify_c3e.py
```

Observed results (`9.85s` total runtime including AST audit and all 8 negative controls, zero warnings):
- AST zero-float audit: `PASS` (`0` float literals, `0` `float()` calls, `0` true divisions, `0` asserts)
- Target rational: $R = 1272558363897332129 / 10^{18} = 1.272558363897332129$
- Block margin: $\Delta_{\text{lo}} = \log Z_{D2}^{(32),\text{lo}} - R \log Z_{S2}^{(32),\text{hi}} > +138.903311 \times 10^{-18}$
- Main term $N \Delta_{\text{lo}} > 10^{209}$ vs finite-$N$ penalty $< 10^{198}$
- Planted negative controls rejected: **8/8** (`NC1` overclaimed `1.272558363897332130`, `NC2` carry-free violation, `NC3` non-coprime `(14150, 14184)`, `NC4` too-small `N = 10^100`, `NC5` corrupted semigroup, `NC6` small-gap `(13963, 13968)` chained, `NC7` bad scale `(10001, 10036)`, `NC8` previous record `[See2026-3ae]` 2-var `(13963, 13968)` rejected at new $R$).

## Artifacts and SHA-256 Checksums

- `verify_c3e.py`: `607633242e555f826dc063712f251a30f7f51345a34565c8db47a4b2fd05d107`
- `cert_c3e.json`: `1a29ffd1b85b6a5e3e32195b05dfedaa3354918de68f9add8362d2b4e0eb721b`
