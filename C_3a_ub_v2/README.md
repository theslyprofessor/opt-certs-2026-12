# New World-Record Upper Bound on the Gyarmati-Hennecart-Ruzsa Constant $C_{3a}$

## Result

For every pair of finite nonempty subsets $X, Y$ of any abelian group $G$ (no 2-torsion assumption required):

$$|X - Y| \le |X + Y|^{\lambda}, \qquad \lambda = \frac{718201668337333}{499999999999211} = 1.436403336676\dots$$

By the multiscale Plunnecke-Ruzsa transfer $C_{3a} \le 2 - 1/\lambda$ (Kleinwaks [K2026c], Du [Du2026-3a]), this yields the exact rational upper bound on the Gyarmati-Hennecart-Ruzsa sum-difference constant:

$$C_{3a} \le \frac{936403336675455}{718201668337333} = 1.303816710483\dots < 1.303817.$$

### Comparison with Prior Records

| Source | Group assumption | Exponent $\lambda$ | Upper bound on $C_{3a}$ | Margin gained by this work |
| --- | --- | --- | --- | --- |
| [Du2026-3a] (all abelian) | All abelian | $1.438964503270\dots$ | $1.305055825\dots$ | $\Delta \lambda = 2.5612 \times 10^{-3}$ |
| [Du2026-3a] (live TF) | 2-torsion-free | $1.437536882469\dots$ | $1.304365674234\dots$ | $\Delta C_{3a} = 5.4896 \times 10^{-4}$ |
| [NW2026-3a-UB] (PR #1124) | 2-torsion-free | $1.437535571818\dots$ | $1.30436504$ | $\Delta C_{3a} = 5.4833 \times 10^{-4}$ ($\Delta \lambda = 1.1322 \times 10^{-3}$) |
| **This work (`C_3a_ub_v2`)** | **All abelian** | **$1.436403336676\dots$** | **$1.303816710483\dots$** | **New record** |

## Proof Architecture

Let $X, Y \subset G$ be finite nonempty subsets of an abelian group $G$, with $L = \log |X - Y|$ and $S = \log |X + Y|$. Choose a representative $(x_d, y_d) \in X \times Y$ with $x_d - y_d = d$ for each $d \in X - Y$, and let $(X_1, Y_1) = (x_D, y_D)$ for $D \sim \mathrm{Unif}(X - Y)$. Then $H(X_1, Y_1) = H(X_1 - Y_1) = L$, $X_1 - Y_1$ uniquely determines $(X_1, Y_1)$ on the support of $\nu$ (the unlock property), and $H(X_a + Y_b) \le S$ for independent copies $(X_a, Y_a), (X_b, Y_b) \sim \nu$.

The proof introduces two new ingredients coupled directly in a single exact integer dual certificate (`cert_c3a_ub_v2.json`, 89.3 KB):

1. **True 3-Copy Entropic Cone $(X_1, Y_1, X_2, Y_2, X_3, Y_3)$**:
   Prior work ([Du2026-3a], [NW2026-3a-UB]) coupled a 2-copy system $(X_1, Y_1, X_2, Y_2)$ with an unstructured independent variable $U$, which at shift $(0, 1)$ corresponds to $U = Y_3$ while discarding $X_3$, $S_3$ copy symmetry, the third unlock $X_3 - Y_3 \mapsto (X_3, Y_3)$, and the 5 additional support bounds involving copy 3. Here we work directly in the 6-variable 3-copy space $\mathbb{Z}^6$ over 221 subspaces using:
   - exact integer containment witnesses with `max_witness_scale = 1` (requiring no division by 2, so valid in every abelian group $G$),
   - full $S_3$ copy-permutation symmetry and disjoint-block independence across the 3 copies,
   - all 9 support bounds $H(X_a + Y_b) \le S$ ($a, b \in \{1, 2, 3\}$),
   - Shannon monotonicity and submodularity,
   - the Matus (2007) 5-variable family $M_5(k), M_5^{\mathrm{sw}}(k)$, the Csirmaz-Csirmaz (2026) 5-variable family $C_5(k), C_5^{\mathrm{sw}}(k)$, and the Dougherty-Freiling-Zeger 4-variable inequality $\mathrm{DFZ}_7$.

2. **New Closed-Form Shifted 2-Copy + $U$ Family `M5_new(k)` on the Unsymmetrized Convolution Grid**:
   Let $h(i, j) = H(\sum_{a=1}^i X_a + \sum_{b=1}^j Y_b)$ be the unsymmetrized convolution entropy grid for $0 \le i, j \le 15$ (no symmetry assumption $h(i, j) = h(j, i)$ is used anywhere). For any shift $(s_i, s_j)$ with independent $U = S_{s_i, s_j}$ and any integer $k \ge 1$, applying Matus's $M_5(k) \ge 0$ to
   $$(a, b, c, d, z) = (X_1 + Y_2 + U,\; (X_1, Y_1),\; X_1 + X_2 + U,\; X_1 + Y_2,\; X_1 + X_2 + U)$$
   gives exact closed-form expressions for all subsets except $cd = (X_1 + X_2 + U, X_1 + Y_2)$, which enters $M_5(k) \ge 0$ with negative coefficient $-k$. By copy swap and one submodularity step on $A = (X_1 + X_2, U)$ and $B = (X_1 + X_2 + U, Y_1 + X_2)$ (where $(X_1 + X_2) - (Y_1 + X_2) = X_1 - Y_1$ unlocks $(X_1, Y_1)$, giving $A \vee B = (X_1, Y_1, X_2, U)$ and $A \wedge B \supseteq X_1 + X_2 + U$), we obtain
   $$H(X_1 + X_2 + U, X_1 + Y_2) \ge L + h(1, 0) + h(s_i + 2, s_j) - h(2, 0).$$
   Substituting this lower bound yields the valid linear inequality family `M5_new(k)` (and its $(X \leftrightarrow Y)$-mirror `M5_new_sw(k)`) for all $k \ge 1$ and all shifts $(s_i, s_j)$ in every abelian group.

3. **Exact Integer Dual Cancellation**:
   The certificate specifies nonnegative integer multipliers on all inequality rows and integer multipliers on all equality rows (linking the 10 3-copy anchors directly to the unsymmetrized grid entries $L, h(1,0), h(0,1), h(2,0), h(1,1), h(0,2), h(3,0), h(2,1), h(1,2), h(0,3)$), plus nonnegative integer drops and absorbs. Every grid variable $h(i, j)$ and every 3-copy subspace variable $H(u)$ cancels identically to $0$ in exact arbitrary-precision integer arithmetic, leaving
   $$999999999998422 \cdot L \le 1436403336674666 \cdot S.$$

## Verification

Run the standalone pure-stdlib zero-float verifier:

```bash
python3 -W error verify_c3a_ub_v2.py
```

The verifier performs:
- an AST self-audit confirming zero float literals, zero `float()` calls, and zero `assert` statements;
- exact integer verification of every subspace witness, permutation, block-independence check, non-Shannon mask identity, derived `M5_new(k)` / `M5_new_sw(k)` cut, and zero-residual cancellation;
- 8 planted-error negative controls (`NC1` through `NC8`), all of which must be rejected.

Runtime: `< 0.1s` on a single CPU core.
