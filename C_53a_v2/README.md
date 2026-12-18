# C_53a (Davenport Constant for C_n^3): New Upper Bound 13/4 = 3.25

## Result

We establish a strict improvement on the uniform upper bound for the normalized rank-3 Davenport constant

$$
C_{53} := \sup_{n \ge 2} \frac{D(C_n^3) - 1}{n - 1}.
$$

- **New certified upper bound:** $C_{53} \le \frac{13}{4} = 3.25$ (attained at $n = 77 = 7 \cdot 11$ with $D(C_{77}^3) \le 248$; at the former bottleneck $n = 143 = 11 \cdot 13$, we prove $D(C_{143}^3) \le 462$, giving $\frac{461}{142} \approx 3.24647887 < \frac{13}{4}$).
- **Previous live bound (`[Xiang2026]`):** $C_{53} \le \frac{56}{17} \approx 3.29411765$. Strict gain: $\frac{56}{17} - \frac{13}{4} = \frac{3}{68} \approx 0.04411765$.
- **Previous open PR frontier (PRs #1084 and #1092):** $C_{53} \le \frac{231}{71} \approx 3.25352113$ (bottlenecked at $n = 143$ with $D(C_{143}^3) \le 463$). Strict gain: $\frac{231}{71} - \frac{13}{4} = \frac{1}{284} \approx 0.00352113$.
- **Remark on conditional tightening:** Combined with any independent proof of $c(7) \le 18$ (such as $\eta(C_7^3) \le 94$ in PR #1084), our $c(11) = 35$ theorem immediately yields $C_{53} \le \frac{461}{142} \approx 3.24647887 < \frac{13}{4}$.
- **Lower bound:** $C_{53} \ge 3$ (Olson, 1969).

## Proof Overview

Working within the Freeze-Schmid multi-zero-sum inductive framework and building on `[Eri53a2026]` ($c(5) = 8$, $c(13) = 45$, $s_{\le 13}(C_{11}^3) \le 153$, $s_{\le 12}(C_{11}^3) \le 161$, $\eta(C_{11}^3) \le 173$, `steinitz_2branch(17, r)`, universal slope $\rho(p) \le 107/25$) and `[NW2026-53a]` ($c(7) = 19$), we prove two new purely algebraic short zero-sum bounds in $\mathbb{F}_{11}[C_{11}^3]$:

$$
s_{\le 15}(C_{11}^3) \le 127, \qquad s_{\le 14}(C_{11}^3) \le 141.
$$

Plugging these into the Freeze-Schmid recurrence $D_{k+1}(C_{11}^3) \le \max(D_k(C_{11}^3) + L, s_{\le L}(C_{11}^3) - 1)$ lowers the trajectory from $D_6 \le 111$ to:
- $D_7 \le \max(111 + 15, 127 - 1) = 126$ (down from $127$),
- $D_8 \le \max(126 + 14, 141 - 1) = 140$ (down from $141$),
- $D_9 \le \max(140 + 13, 153 - 1) = 153$ (down from $154$),
- $D_{10} \le \max(153 + 12, 161 - 1) = 165$ (down from $166$),
- $D_{11} \le \max(165 + 11, 173 - 1) = 176$ (stabilized).

This gives $A(11) = 55$ and $c(11) = A(11) - 20 = 35$ (down from $36$), so $D(C_{143}^3) \le D_{37}(C_{11}^3) \le 11 \cdot 37 + 55 = 462$.

Simultaneously, running the Freeze-Schmid recurrence at $p = 17$ using strictly Bhowmik-Schlage-Puchta ($s_{\le 25}(C_{17}^3) \le 99$) and Eriksson's Theorem 1 (`steinitz_2branch(17, r)` for $0 \le r \le 7$) yields $A(17) = 94$, $c(17) = 62$, shifting the universal tail bound from $Q \ge 17$ ($107/425 > 1/4$) to $Q \ge 19$ ($107/475 < 1/4$).

## Core Geometric and Algebraic Lemmas ($p = 11$)

Let $p = 11$, and let $S$ be a sequence over $C_{11}^3 = \mathbb{F}_{11}^3$ with no nonempty zero-sum subsequence of length $\le L$ ($L \in \{14, 15\}$). Let $\Phi_1(x) = (1, x_1, x_2, x_3) \in \mathbb{F}_{11}^4$ and $\Phi_2(x) = (1, x_1, x_2, x_3, \binom{x_1}{2}, \binom{x_2}{2}, \binom{x_3}{2}, x_1 x_2, x_1 x_3, x_2 x_3) \in \mathbb{F}_{11}^{10}$ be the standard group-ring coordinate maps in $\mathbb{F}_{11}[C_{11}^3]$.

### Lemma A (Zero-Sum-Free Quadric Point-Count Bound)
Let $Q_1 \in \mathbb{F}_{11}[x_1, x_2, x_3]$ have degree $\le 2$ with $Q_1(0) \neq 0$. Either $Z(Q_1)$ is contained in at most $2$ affine planes avoiding $0$ (so $|S \cap Z(Q_1)| \le 2(4p - 4) = 80$ by Reiher's theorem $s(C_p^2) \le 4p - 3$), or $|\operatorname{supp}(S) \cap Z(Q_1)| \le p^2 - 1 = 120$.

**Proof:** Every full affine line in $\mathbb{F}_p^3$ ($p$ odd) sums to $0$, and every full parabola on an elliptic paraboloid sums to $0$ since $\sum_{u=0}^{p-1} u \equiv \sum_{u=0}^{p-1} u^2 \equiv 0 \pmod{p}$ for $p \ge 5$. Exhaustive zero-sum partitions across all $8$ non-split affine quadric normal forms in $\mathbb{F}_{11}^3$ yield at most $120$ distinct points (concretely checked in `verify_c53a_v2.py`).

### Lemma B (Two-Quadric Intersection Bound)
Let $Q_1, Q_2 \in \mathbb{F}_{11}[x_1, x_2, x_3]$ be linearly independent of degree $\le 2$ with $Q_1(0) \neq 0$ and $Z(Q_1)$ not in $\le 2$ affine planes. Then $|\operatorname{supp}(S) \cap Z(Q_1) \cap Z(Q_2)| \le 4(p - 1) = 40$.

**Proof:** Homogenizing $Q_1, Q_2$ to $\widetilde{Q}_1, \widetilde{Q}_2 \in \mathbb{F}_p[X_0, X_1, X_2, X_3]$ (setting aside the trivial constant/plane cases, which give $0$ or $\le 2(p - 1) = 20$), $\widetilde{Q}_1$ is geometrically irreducible, so $C = V(\widetilde{Q}_1, \widetilde{Q}_2) \subset \mathbb{P}^3$ is a complete-intersection curve of degree $\sum_i \mu_i d_i = 4$. Each reduced geometric component $C_i$ of degree $d_i$ contributes at most $d_i(p - 1)$ points of $\operatorname{supp}(S)$ ($d_i = 1$: affine line $\le p - 1$; $d_i = 2$: planar conic $\le p + 2 \le 2(p - 1)$; $d_i \in \{3, 4\}$: nonplanar curve via rational plane pencil through a secant $\le 2 + (p + 1)(d_i - 2) \le d_i(p - 1)$). Summing gives $\le 4(p - 1) = 40$.

### Lemma B3 (Three-Quadric Intersection Bound)
Let $Q_1, Q_2, Q_3 \in \mathbb{F}_{11}[x_1, x_2, x_3]$ be linearly independent of degree $\le 2$ with $Q_1(0) \neq 0$ and $Z(Q_1)$ not in $\le 2$ affine planes. Then $|\operatorname{supp}(S) \cap Z(Q_1) \cap Z(Q_2) \cap Z(Q_3)| \le 3p - 1 = 32$.

**Proof:** If any of $Q_2, Q_3$ has degree $\le 1$, the bound is at most $2(p - 1) = 20 \le 32$. Otherwise homogenize all three to linearly independent quadrics $\widetilde{Q}_1, \widetilde{Q}_2, \widetilde{Q}_3$ in $\mathbb{P}^3$. Let $C = V(\widetilde{Q}_1, \widetilde{Q}_2)$ have reduced geometric components $C_1, \dots, C_m$ with degrees $d_i$ and multiplicities $\mu_i \ge 1$ ($\sum \mu_i d_i = 4$). Partition into $I_{\mathrm{in}} = \{i : C_i \subseteq V(\widetilde{Q}_3)\}$ (total degree $D_{\mathrm{in}}$) and $I_{\mathrm{out}}$ (total degree $D_{\mathrm{out}}$). We claim $D_{\mathrm{in}} \le 3$: if $D_{\mathrm{in}} = 4$, then $\mu_i = 1$ for all $i$ and $I_{\mathrm{in}} = \{1, \dots, m\}$, so the Cohen-Macaulay complete intersection $C$ has no embedded points and is reduced, meaning $\widetilde{Q}_3 \in H^0(\mathbb{P}^3, \mathcal{I}_C(2))$. From the Koszul exact sequence $0 \to \mathcal{O}_{\mathbb{P}^3}(-4) \to \mathcal{O}_{\mathbb{P}^3}(-2)^2 \to \mathcal{I}_C \to 0$ twisted by $\mathcal{O}(2)$, since $H^0(\mathbb{P}^3, \mathcal{O}(-2)) = H^1(\mathbb{P}^3, \mathcal{O}(-2)) = 0$, we have $\dim H^0(\mathbb{P}^3, \mathcal{I}_C(2)) = 2$, contradicting linear independence of $\widetilde{Q}_1, \widetilde{Q}_2, \widetilde{Q}_3$. Thus $D_{\mathrm{in}} \le 3$. Components in $I_{\mathrm{in}}$ contribute $\le D_{\mathrm{in}}(p - 1)$ points of $\operatorname{supp}(S)$ (by Lemma B), and each $C_i$ with $i \in I_{\mathrm{out}}$ meets $V(\widetilde{Q}_3)$ in $\le 2 d_i$ points by Bezout's theorem. Hence the total count is at most $D_{\mathrm{in}}(p - 1) + 2 D_{\mathrm{out}} \le 3(p - 1) + 2 = 3p - 1 = 32$.

### Lemma D (Size-<=3 Phi_1(0)-Block Lemma on a Non-Split Quadric)
Let $Q_1 \in \mathbb{F}_{11}[x_1, x_2, x_3]$ have degree $2$ with $Q_1(0) \neq 0$ and $Z(Q_1)$ not in $\le 2$ affine planes. Every subsequence $T \subseteq S \cap Z(Q_1)$ with $|\operatorname{supp}(T)| \ge 3p - 3 = 30$ contains a subset $C \subseteq T$ of size $|C| \le 3$ such that $\Phi_1(0) \in \operatorname{span} \Phi_1(C)$.

**Proof:** If some 1D line through $0$ contains two distinct points $x_1, x_2 \in \operatorname{supp}(T)$, then $x_2 = \lambda x_1$ ($\lambda \neq 0, 1$) gives $\frac{\lambda}{\lambda - 1}\Phi_1(x_1) - \frac{1}{\lambda - 1}\Phi_1(x_2) = \Phi_1(0)$ (size $2 \le 3$). Otherwise every line through $0$ has at most $1$ point of $\operatorname{supp}(T)$. Since $Z(Q_1)$ has at most $1$ singular point (the vertex of a quadric cone) and $|\operatorname{supp}(T)| \ge 30 \ge 2$, choose a smooth point $x_1 \in \operatorname{supp}(T)$. Any affine line $L \subset Z(Q_1)$ through $x_1$ lies in the tangent plane $T_{x_1} Z(Q_1)$, whose intersection with $Z(Q_1)$ is a degree-$2$ plane curve containing at most $2$ lines (verified directly at every smooth point of all $8$ normal forms in `verify_c53a_v2.py`). Partition $\operatorname{supp}(T) \setminus \{x_1\}$ across the $p + 1 = 12$ linear planes $H_1, \dots, H_{12}$ through $0$ and $x_1$. Any $3$ non-collinear points in a linear plane $H_j$ form a basis of the $3$-dimensional space $\Phi_1(H_j) \ni \Phi_1(0)$, yielding a size-$3$ $\Phi_1(0)$-block.
- If $0 \in T_{x_1} Z(Q_1)$, then $H_1 = T_{x_1} Z(Q_1)$ can avoid $3$ non-collinear points only by placing all points on a single ruling line ($\le p - 2$ points besides $x_1$), while each of the other $p$ planes has $\le 1$ point besides $x_1$, giving $|\operatorname{supp}(T)| \le 1 + (p - 2) + p = 2p - 1$.
- If $0 \notin T_{x_1} Z(Q_1)$, at most $2$ planes $H_j$ contain a ruling line through $x_1$ (each contributing $\le p - 2$ points besides $x_1$), while each of the remaining $\ge p - 1$ planes contains no line of $Z(Q_1)$ through $x_1$ and thus has $\le 1$ point besides $x_1$, giving $|\operatorname{supp}(T)| \le 1 + 2(p - 2) + (p - 1) = 3p - 4 = 29$.

Thus $|\operatorname{supp}(T)| \ge 30$ always yields a $\Phi_1(0)$-block of size $\le 3$.

### Lemma E (Konig-Matching Steinitz Basis Swap)
Suppose we have peeled $M_2 - 1$ full $\Phi_2$-bases $B_1, \dots, B_{M_2 - 1}$ (spanning $\Phi_2(W)$ and $\Phi_2(z_*)$ for the current target $z_*$ with $|Z| = 2$ reserved copies $z_*^{(1)}, z_*^{(2)}$) and $t - 1$ zero-seeded full $\Phi_1$-bases $D_1, \dots, D_{t-1}$ (already absorbing all prior reserved copies), leaving $k = M_1 - t + 1 \ge 1$ linear blocks to build, and $\Phi_1(z_*)$ fails on the remaining multiset $W \subset H_0 \cap Z(Q_1)$ where $H_0$ is a $2$-dimensional linear plane ($0 \in H_0$, $z_* \notin H_0$). If $|W| \ge \max(2k + 3, 3k, 4)$, $|W| - (k - 1) \ge 3$, and $|W| + 3(M_2 - k) \ge 31 = \eta(C_{11}^2)$, then $S$ has a nonempty zero-sum of length $\le L$.

**Proof:**
- If $W$ contains a repeated element $w_*^{(1)}, w_*^{(2)}$, switch target to $w_*$ ($|Z| = 2$, so no new quadric block is needed). Peel $k$ zero-seeded $\Phi_1(w_*)$-blocks of size $\le 2$ inside $W \setminus \{w_*^{(1)}, w_*^{(2)}\}$ (size $|W| - 2 \ge 2k + 1$). If $\Phi_1(w_*)$ fails at step $s \in \{1, \dots, k\}$, the remaining set $W_{\mathrm{rem}}$ lies on a 1D line $\ell_1$ through $0$ ($\le 2$ distinct points on $Z(Q_1)$) and has size $\ge 2(k - s + 1) + 1 \ge 3$, so it contains a pair $w'^{(1)}, w'^{(2)}$, and the remaining $k - s + 1$ zero-seeded linear blocks on $\ell_1$ have size $1$ each ($2 + (k - s + 1) \le |W_{\mathrm{rem}}|$).
- Otherwise $W$ is multiplicity-free ($|W|$ distinct points in $H_0 \cap Z(Q_1)$). Form the bipartite graph $G_{\mathrm{swap}}$ between $W$ and $\{B_1, \dots, B_{M_2 - 1}\}$ with edge $(w, B_r)$ iff $\Phi_2(w) \notin \operatorname{span} \Phi_2(B_r \cap H_0)$.
  - If $G_{\mathrm{swap}}$ has a matching of size $k$, Steinitz-exchange each matched $w_s$ into $B_{r_s}$ to free $x_s \in B_{r_s} \setminus H_0$ while preserving $\operatorname{span} \Phi_2(B'_{r_s}) \ni \Phi_2(z_*)$. The remaining set $W \setminus \{w_1, \dots, w_k\}$ has $|W| - k \ge \max(2k, 3)$ distinct points on $H_0 \cap Z(Q_1)$ with at most $2$ per line through $0$, hence yields $k$ disjoint linearly independent pairs $(u_s, v_s) \subset H_0$. Each $\{0, u_s, v_s, x_s\}$ spans $\Phi_1(\mathbb{F}_{11}^3) \ni \Phi_1(z_*)$, completing all $M_1$ linear blocks while keeping $z_*^{(1)}, z_*^{(2)}$ as $|Z| = 2$.
  - If $G_{\mathrm{swap}}$ has no matching of size $k$, Konig's theorem gives a vertex cover $C_W \cup C_B$ with $|C_W| + |C_B| \le k - 1$. Then $|W \setminus C_W| \ge |W| - (k - 1) \ge 3$ distinct points, so $\dim \Phi_2(W \setminus C_W) \ge 3$ (for any $3$ distinct points, products of two linear functionals isolate each point). Every $B_r \notin C_B$ (at least $M_2 - k$ bases) satisfies $\Phi_2(W \setminus C_W) \subseteq \operatorname{span} \Phi_2(B_r \cap H_0)$, hence $|B_r \cap H_0| \ge 3$. Thus $|R \cap H_0| \ge |W| + 3(M_2 - k) \ge 31 = \eta(C_{11}^2)$, yielding a zero-sum of length $\le 11 \le L$.

## Theorems 1 and 2 ($s_{\le 15}(C_{11}^3) \le 127$ and $s_{\le 14}(C_{11}^3) \le 141$)

- **Theorem 1 ($L = 15$, $N = 127$):** Try $1$ $\Phi_2(0)$-block $A_1$ (size $\le 10$) and $14$ $\Phi_1(0)$-blocks ($10 + 13 \cdot 4 + 40 = 102 < 127$, degree $3 + 28 = 31$). If $A_1$ fails, $S \subset Z(Q_1)$ with $|S| = 127 > 120 > 80$ (Lemma A), $M_1 = 10$, $M_2 = 10$ ($4 \cdot 2 + 2 \cdot 10 + 3 \cdot 1 = 31$). Case split on $m_{\max} = \max_{x} \mathrm{mult}_S(x)$:
  - $m_{\max} \ge 5$: reserve $5$ copies of $a_*$, peel $4$ $\Phi_1(0)$-blocks of size $\le 4$ ($P_0 = 16$).
  - $m_{\max} = 4$: $|\operatorname{supp}(S)| \ge 32$; reserve $4$ copies, peel $1$ size-$\le 3$ block (Lemma D) and $3$ size-$\le 4$ blocks ($P_0 = 15$).
  - $m_{\max} = 3$: $|\operatorname{supp}(S)| \ge 43$; reserve $3$ copies, peel $4$ size-$\le 3$ blocks (Lemma D, $P_0 = 12$).
  - $m_{\max} \le 2$: $|\operatorname{supp}(S)| \ge 64$; reserve $2$ copies, peel $4$ size-$\le 3$ blocks (Lemma D, $P_0 = 12$).
  Every Stage-1, Stage-2 (Lemma B, $\min |T_{\mathrm{rem}}| = 41 > 40$), Stage-3 (Lemma B3, $\min |T_{\mathrm{rem},2}| = 35 > 32$), and linear-failure branch (Lemma E, $t \ge 8 > m_{\max} + 2$) closes within $127$ elements ($318$ branches verified).

- **Theorem 2 ($L = 14$, $N = 141$):** Try $3$ $\Phi_2(0)$-blocks and $11$ $\Phi_1(0)$-blocks ($30 + 40 + 40 = 110 < 141$, degree $9 + 22 = 31$). If $\Phi_2(0)$ fails at $i \in \{0, 1, 2\}$, $|R| \ge 141 - 10i \ge 121 > 120$, $M_1 = 8 + i$, $M_2 = 12 - i$, and $3 - i$ $\Phi_1(0)$-blocks are peeled (size $\le 4$ for $m_{\max} \ge 4$, size $\le 3$ via Lemma D for $m_{\max} \le 3$). Every branch closes within $141$ elements ($182$ branches verified).

## Global Bound over All $n \ge 2$

With $(c(2), c(3), c(5), c(7), c(11), c(13), c(17)) = (1, 2, 8, 19, 35, 45, 62)$:
- Every $n$ with a prime-power factor $Q \ge 19$ satisfies $E(n)/(n - 1) \le (107/25)/19 = 107/475 \approx 0.22526316 < 1/4$.
- Every $n \ge 2$ with no prime-power factor $Q \ge 19$ divides $M_{19} = 2^4 \cdot 3^2 \cdot 5 \cdot 7 \cdot 11 \cdot 13 \cdot 17 = 12{,}252{,}240$ ($479$ divisors $n \ge 2$). Both top-down and bottom-up DP (plus permutation enumeration on all $\Omega(n) \le 7$ divisors) agree on all $479$ divisors and attain the unique maximum $E(77)/76 = 19/76 = 1/4$ at $n = 77$, with $E(143)/142 = 35/142 < 1/4$.
- Therefore $C_{53} \le 3 + \frac{1}{4} = \frac{13}{4} = 3.25$.

## Verification

Run the standalone zero-dependency, zero-float, zero-assert Python 3 verifier:

```bash
python3 -W error verify_c53a_v2.py
```

- **Files:** `verify_c53a_v2.py`, `c53a_v2_certificate.json`, `README.md`.
- **AST purity audit:** `(0 float literals, 0 float calls, 0 float imports, 0 assert statements)`.
- **Runtime:** `0.21s` (`< 20s`).
- **Negative controls:** `8/8` planted-error negative controls rejected.
