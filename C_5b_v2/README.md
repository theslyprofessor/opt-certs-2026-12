# A Certified 29/53 Lower Bound for Erdos Problem #757 (Tao Constant C_5b)

## 1. Main Result and Record Summary

Let $A \subset \mathbb{R}$ be a finite $(4,5)$-set, meaning that every four-element subset of $A$ determines at least five distinct positive differences (equivalently, $|B - B| \ge 11$ for every $B \subseteq A$ with $|B| = 4$). Let $h(A)$ denote the maximum cardinality of a Sidon subset $S \subseteq A$ (a subset with all unordered pair sums distinct, including doubles $2x$). The constant $C_{5b}$ in Terence Tao's `teorth/optimizationproblems` ledger (Erdos Problem #757) is defined by
$$C_{5b} := \inf_{A} \frac{h(A)}{|A|},$$
where the infimum ranges over all nonempty finite $(4,5)$-sets $A \subset \mathbb{R}$.

**Main Theorem.** *Every finite $(4,5)$-set $A \subset \mathbb{R}$ of cardinality $N$ whose three-term arithmetic progression hypergraph has $c$ nontrivial components satisfies*
$$h(A) \ge \frac{29N + 15c}{53}.$$
*Consequently,*
$$C_{5b} \ge \frac{29}{53} = 0.5471698113207547\ldots$$

### Comparison with Live Ledger Bounds (`constants/5b.md`)

| Metric | Value | Source |
| :--- | :--- | :--- |
| Live certified lower bound | $7/13 \approx 0.538462$ | Iqbal [Iqb2026n], Lean 4 + replay [S2026e] |
| Live provisional lower bound | $6/11 \approx 0.545455^*$ | Pan Arabica Systems [PA2026], Lean 4 + replay [S2026g] |
| **This work (certified LB)** | **$29/53 \approx 0.547170$** | **Zero-float AST-certified proof & verifier (`verify_c5b_v2.py`)** |
| Live certified upper bound | $5/9 \approx 0.555556$ | [EPD26], [OPL26], Lean 4 + Palomar |
| Gain over live LB ($6/11$) | $+1/583 \approx +0.001715$ | Closes $16.98\%$ of the open interval $[6/11, 5/9]$ |

*Note: In Tao's `constants/5b.md` ledger, an asterisk (`*`) marks a provisional bound pending either Palomar registration or full second-party `leanchecker`/`nanoda_bin` replay.*

### Structural Improvements Over Prior Drafts

An unrefereed research draft (`FIFTY-THREE.md` in `1337isnot1337/solved-conjectures`, Dec 2026, not in `constants/5b.md` and without Lean or independent verification) outlined a $29/53$ route via `FORTY-TWO.md` and `THIRTY-THREE.md`, relying on the unverified 33-coefficient inequality $8n + 7m + 4 - 33\tau \ge 0$ (which itself required an unverified 103,880,481-case attachment enumeration). This work produces a complete, self-contained, independently verified proof with three key advances:

1. **Complete elimination of the 33-coefficient inequality (`THIRTY-THREE.md`).**
   - In the subcubic theorem (Section 5), instead of invoking $8n + 7m + 4 - 33\tau \ge 0$ to discard $(k, \ell) \in \{(1,0), (1,1), (2,0)\}$, we exhaustively certify all four surviving tree families $(k, \ell) \in \{(1,0), (1,1), (2,0), (2,1)\}$ directly (Lemma F6).
   - In the final high-degree closure (Section 6.5), instead of using $h = 3p - D + 4 \ge 0$ to bound the number $k$ of compressed high points, we derive the exact 3-line Diophantine identity
     $$n_K + 40k = 88$$
     solely from $Z_{42}(K) = 8$ and the Lean-verified I11 inequality $p(H) = 3n + 2m - 11\tau = 0$ (`[PA2026]`). Together with $n_K \ge 3k$ and sparsity $k \ge 2$, this immediately forces $43k \le 88$, hence uniquely $k = 2$, $n_K = 8$, $\tau_K = 4$, and a copy of $Q_8$ on the 6 ordinary edges (Lemma F7).
2. **Only two verified external dependencies.** The proof depends exclusively on Ma-Tang [MT26] (Lemmas 2.3 and 2.4, also Lean-checked in [OPL26] and [PA2026]) and Pan Arabica Systems [PA2026] (`PA757.sparse_inequality`, Lean 4 + [S2026g] replay).
3. **Zero-float, pure-stdlib, under-25s exact verification.** Every single finite and exact-algebraic claim (Lemmas F1 through F7) is machine-verified by [verify_c5b_v2.py](file:///home/ntiruviluamala/math-wave/records/C_5b_v2/verify_c5b_v2.py) using [c5b_v2_cert.json](file:///home/ntiruviluamala/math-wave/records/C_5b_v2/c5b_v2_cert.json) (3.14 MB) in ~15 seconds with zero float literals, zero `float()` calls, zero `assert` statements, zero warnings under `-W error`, and 9/9 planted-error negative controls rejected.

---

## 2. External Citation Exact-Hypothesis Verification (Gate 4)

| Field | Ma & Tang [MT26] (arXiv:2602.23282) | Pan Arabica Systems [PA2026] (`Formal757.lean`) |
| :--- | :--- | :--- |
| Source & ID | Lemmas 2.3 and 2.4 (also formalized in [OPL26] `LowerBound.lean` and [PA2026] `SparseReduction.lean`) | Theorem `PA757.sparse_inequality` (commit `8f4f3ed`, replayed by Salavatov [S2026g]) |
| Exact Statement | For any finite $(4,5)$-set $A \subset \mathbb{R}$, its 3-AP hypergraph $H_A$ is a finite linear $F_7$-free 3-uniform hypergraph; every nonempty subset of edges $F$ satisfies $|V(F)| \ge |F| + 2$; and $h(A) = |A| - \tau(H_A)$. | For every finite linear $F_7$-free 3-uniform hypergraph $H$ in which every $k \ge 2$ vertices span at most $k - 2$ edges, $11\tau(H) \le 3n(H) + 2m(H)$, where $n(H)$ counts non-isolated vertices and $m(H)$ counts edges. |
| Quantifiers & Domain | Finite sets $A \subset \mathbb{R}$; holds uniformly with no $N_0$ threshold. | Finite hypergraphs on arbitrary ambient vertex type; holds uniformly including $m = 0$. |
| Regularity / Shape | Linearity (at most 1 shared point per edge pair), $F_7$-free (extra edges on the 7 points allowed), hereditary sparsity $e(S) \le |S| - 2$ for $|S| \ge 2$. | Identical class $\mathcal{C}$ (finite, linear, $F_7$-free, $e(S) \le |S| - 2$ for $|S| \ge 2$). |
| Normalization | Sidon subset = no nontrivial $x + y = z + w$; $(4,5)$-set forbids $a + b = c + d$ on 4 distinct reals, leaving only 3-APs $a + c = 2b$. | $\tau(H)$ = minimum cardinality of a vertex subset meeting every edge; $n(H)$ excludes isolated vertices. |
| Our Instantiation | Section 3 (reduces $(4,5)$-set to class $\mathcal{Q} \subset \mathcal{C}$). | Section 6 (defines $p(H) = 3n + 2m - 11\tau \ge 0$ on every $H \in \mathcal{Q}$). |
| Match? | **Yes (Exact)** | **Yes (Exact)** |

---

## 3. Reduction from $(4,5)$-Sets to Class $\mathcal{Q}$ and $Q_8$ Exclusion

### 3.1 Definitions

A **linear triple system** (linear 3-uniform hypergraph) $H = (V, E)$ consists of a finite set of vertices $V$ and a family $E$ of 3-element subsets (edges) of $V$ such that $|e \cap f| \le 1$ for all distinct $e, f \in E$. Unless explicitly retaining isolated vertices during a deletion step, we drop isolates so that $n = |V|$ counts vertices of positive degree, $m = |E|$ counts edges, and $c$ counts connected components with at least one edge. Two vertices are **adjacent** if they lie in a common edge. A **leaf** is a vertex of degree 1; a **cubic** vertex has degree 3; a **high** vertex has degree at least 4.

A **transversal** of $H$ is a subset $T \subseteq V$ meeting every edge of $H$, and $\tau(H)$ is the minimum cardinality of a transversal. A system $H$ is **critical** (edge-critical) if $\tau(H - e) = \tau(H) - 1$ for every $e \in E$. A vertex $v$ is **available** if $v$ lies in some minimum transversal of $H$; two distinct vertices $u, v$ are **compatible** if $\{u, v\}$ is contained in some minimum transversal of $H$, and **incompatible** otherwise.

Define the two forbidden configurations:
$$F_7 := \{012, 034, 056, 135, 246\}, \qquad Q_8 := \{035, 046, 145, 167, 236, 257\}.$$
Note that $Q_8$ consists of two centers (vertices 5 and 6) each incident to three pairwise disjoint pairs on the same six other vertices $\{0, 1, 2, 3, 4, 7\}$; by linearity the two perfect matchings form a 6-cycle.

Define **class $\mathcal{Q}$** to be the family of finite linear triple systems $H$ such that:
1. $H$ is **hereditarily sparse**: every nonempty subset $F \subseteq E$ spans at least $|F| + 2$ vertices (equivalently, every subset $S \subseteq V$ with $|S| \ge 2$ spans at most $|S| - 2$ edges);
2. $H$ contains no subhypergraph isomorphic to $F_7$;
3. $H$ contains no subhypergraph isomorphic to $Q_8$.

### 3.2 Lemma F1 ($Q_8$ Exclusion for $(4,5)$-Sets)

**Lemma 3.1.** *The three-term arithmetic progression hypergraph $H_A$ of any finite $(4,5)$-set $A \subset \mathbb{R}$ belongs to class $\mathcal{Q}$.*

*Proof.* Linearity, $F_7$-freeness, and hereditary sparsity hold by [MT26] (Lemmas 2.3 and 2.4). It remains to show that $H_A$ contains no copy of $Q_8$. Suppose for contradiction that eight distinct reals $x_0, \dots, x_7 \in A$ form the six three-term progressions of $Q_8$. Each progression $e = \{a, b, c\}$ has a unique middle element $m(e) \in e$, yielding the linear equation $x_a + x_c - 2x_b = 0$ (when $m(e) = b$). In a $(4,5)$-set:
- No point can be the middle of two distinct progressions (if $x_a + x_c = 2x_b = x_d + x_e$ on four distinct outer points, then $x_a + x_c = x_d + x_e$ forces at most four distinct positive differences among $\{x_a, x_c, x_d, x_e\}$).
- No coincidence $x_p - x_q = 0$ ($p \ne q$) can hold.
- No four-point sum collision $x_a + x_d - x_b - x_c = 0$ on four distinct indices can hold.

There are $3^6 = 729$ choices for the middle tuple $(m(e_0), \dots, m(e_5)) \in \{0, 1, 2\}^6$. Exactly 634 choices repeat a middle vertex. For each of the remaining 95 distinct-middle choices, Lemma F1 in [verify_c5b_v2.py](file:///home/ntiruviluamala/math-wave/records/C_5b_v2/verify_c5b_v2.py) verifies an explicit integer vector $(\lambda_0, \dots, \lambda_5) \in \mathbb{Z}^6$ and positive integer scale $L > 0$ such that
$$\sum_{e=0}^{5} \lambda_e r_e = L \cdot v_{\text{bad}},$$
where $r_e \in \mathbb{Z}^8$ is the progression equation vector for edge $e$, and $v_{\text{bad}}$ is either a coincidence vector $e_p - e_q$ (35 cases) or a four-point sum vector $e_a + e_d - e_b - e_c$ (60 cases). Every case yields a contradiction, so $H_A$ is $Q_8$-free. $\square$

### 3.3 Reduction to Critical Connected Components

Given a finite $(4,5)$-set $A$ of size $N$ with progression hypergraph $H_A$ having $c$ nontrivial components, repeatedly delete edges that do not decrease $\tau$ until every remaining edge is critical. Because deleting a single edge from a nonempty component cannot eliminate the last edge of that component without decreasing $\tau$ from at least 1 to 0, each original nontrivial component retains at least one nontrivial critical component $C_1, \dots, C_{c'}$ with $c' \ge c$. Each $C_i$ is connected, critical, and lies in class $\mathcal{Q}$ (as $\mathcal{Q}$ is closed under taking subhypergraphs). Letting $I = N - \sum_{i=1}^{c'} n(C_i) \ge 0$ count isolated points after reduction, we have $\tau(H_A) = \sum_{i=1}^{c'} \tau(C_i)$.

Once we establish the Main Transversal Inequality
$$W_{53}(H) := 53\tau(H) - 13n(H) - 11m(H) \le 7 \qquad \text{(Theorem 6.1)}$$
for every connected critical $H \in \mathcal{Q}$ with at least one edge, hereditary sparsity $m(C_i) \le n(C_i) - 2$ gives
$$53\tau(C_i) \le 13n(C_i) + 11(n(C_i) - 2) + 7 = 24n(C_i) - 15.$$
Summing over $i = 1, \dots, c'$ and including the $I$ isolates gives
$$53\tau(H_A) \le 24(N - I) - 15c' \le 24N - 15c,$$
so by [MT26] Lemma 2.3,
$$h(A) = N - \tau(H_A) \ge \frac{29N + 15c}{53}.$$

---

## 4. The Strict Matching Rule and Unavailable-Point Matching Rule

The inductions in Sections 5 and 6 rely on a clean bipartite-matching obstruction for critical hypergraphs, proved in full here so no external draft is cited.

Let $H$ be a connected critical linear triple system, and suppose we delete a subset of vertices and further redundant edges to obtain a collection $\mathcal{P}$ of pairwise vertex-disjoint nontrivial connected critical pieces (each a subhypergraph of $H$). Define a **link** for a subcollection $\mathcal{S} \subseteq \mathcal{P}$ to be any edge of $H$ outside $\bigcup_{C \in \mathcal{S}} E(C)$ that meets $\bigcup_{C \in \mathcal{S}} V(C)$. Assign each piece $C \in \mathcal{P}$ an integer **capacity** $\mathrm{cap}(C) \in \{0, 1, 2\}$:
- $\mathrm{cap}(C) = 2$ if every pair of distinct vertices of $C$ is compatible in $C$ (and every vertex is available);
- $\mathrm{cap}(C) = 1$ if every vertex of $C$ is available in $C$, but some pair is incompatible;
- $\mathrm{cap}(C) = 0$ if some vertex of $C$ is unavailable in $C$.

**Lemma 4.1 (Strict Matching Rule).** *Let $H$ be a connected critical triple system and $\mathcal{P}$ a family of vertex-disjoint nontrivial connected critical proper subhypergraphs of $H$. For every nonempty subcollection $\mathcal{S} \subseteq \mathcal{P}$ of pieces with positive capacity, letting $L(\mathcal{S})$ denote the set of links meeting $\mathcal{S}$, we have*
$$|L(\mathcal{S})| \ge 1 + \sum_{C \in \mathcal{S}} \mathrm{cap}(C).$$

*Proof.* Suppose for contradiction that $|L(\mathcal{S})| \le \sum_{C \in \mathcal{S}} \mathrm{cap}(C)$, and choose a minimal nonempty $\mathcal{S}$ violating the strict inequality. Replace each piece $C \in \mathcal{S}$ by $\mathrm{cap}(C)$ copies of $C$ to form a bipartite graph between $L(\mathcal{S})$ and the multiset of piece copies, placing an edge whenever a link meets $C$. Since $H$ is connected and each $C \in \mathcal{S}$ is proper, $|L(\mathcal{S})| \ge 1$.

We verify Hall's marriage condition from $L(\mathcal{S})$ into the piece copies. For any subset $F \subseteq L(\mathcal{S})$, let $\mathcal{N}(F) \subseteq \mathcal{S}$ be the set of pieces met by $F$, and set $\mathcal{T} := \mathcal{S} \setminus \mathcal{N}(F)$. If $\mathcal{T} = \emptyset$, then $|F| \le |L(\mathcal{S})| \le \sum_{C \in \mathcal{S}} \mathrm{cap}(C) = \sum_{C \in \mathcal{N}(F)} \mathrm{cap}(C)$. If $\mathcal{T} \ne \emptyset$ and $\mathcal{T} \subsetneq \mathcal{S}$, then no link of $F$ meets $\mathcal{T}$, so $L(\mathcal{T}) \subseteq L(\mathcal{S}) \setminus F$. By minimality of $\mathcal{S}$,
$$|L(\mathcal{S})| - |F| \ge |L(\mathcal{T})| \ge 1 + \sum_{C \in \mathcal{T}} \mathrm{cap}(C),$$
and subtracting from $|L(\mathcal{S})| \le \sum_{C \in \mathcal{S}} \mathrm{cap}(C)$ yields
$$|F| \le \sum_{C \in \mathcal{N}(F)} \mathrm{cap}(C) - 1 < \sum_{C \in \mathcal{N}(F)} \mathrm{cap}(C).$$
(If $F = \emptyset$, $|F| = 0 \le 0$ trivially.) By Hall's theorem, every link $e \in L(\mathcal{S})$ can be assigned to an incident piece $C(e) \in \mathcal{S}$ so that each $C \in \mathcal{S}$ receives at most $\mathrm{cap}(C)$ links.

Pick any link $e_0 \in L(\mathcal{S})$ and let $T$ be a minimum transversal of $H - e_0$ (so $|T| = \tau(H) - 1$ by criticality of $H$). For each $C \in \mathcal{S}$, $T \cap V(C)$ is a transversal of $C$ (as $e_0 \notin E(C)$), so $|T \cap V(C)| \ge \tau(C)$. Replace $T \cap V(C)$ on every $C \in \mathcal{S}$ by a minimum transversal $T_C$ of $C$ (size $\tau(C)$) meeting all links assigned to $C$: this is possible because $\mathrm{cap}(C) = 1$ permits prescribing any single contact and $\mathrm{cap}(C) = 2$ permits prescribing any two contacts in $C$. The resulting vertex set $T'$ satisfies $|T'| \le |T| = \tau(H) - 1$, covers all edges outside $\bigcup_{C \in \mathcal{S}} E(C) \cup L(\mathcal{S})$ (agreeing with $T$ outside $\bigcup_{C \in \mathcal{S}} V(C)$), covers every $E(C)$, and covers every link in $L(\mathcal{S})$ including $e_0$. Thus $\tau(H) \le |T'| \le \tau(H) - 1$, contradiction. $\square$

**Corollary 4.2 (Unavailable-Point Matching Rule).** *Suppose $L$ is a subhypergraph of a connected critical $H$ whose set $U$ of contacts with $E(H) \setminus E(L)$ consists entirely of vertices unavailable in $L$. Delete a non-isolated vertex $x \in U$ from $L$ and remove $r$ further redundant edges in $L - x$ to obtain a family $\mathcal{P}$ of nontrivial connected critical pieces. Let $E_{\mathrm{in}}$ be the set of edges of $L$ removed in this process (incident to $x$ plus the $r$ redundant edges). Then for every nonempty subcollection $\mathcal{S} \subseteq \mathcal{P}$ of positive-capacity pieces, letting $E_{\mathrm{in}}(\mathcal{S}) \subseteq E_{\mathrm{in}}$ be the removed edges of $L$ meeting $\mathcal{S}$, we have*
$$\sum_{C \in \mathcal{S}} \mathrm{cap}(C) \le |E_{\mathrm{in}}(\mathcal{S})|.$$

*Proof.* Suppose for contradiction that $|E_{\mathrm{in}}(\mathcal{S})| \le \sum_{C \in \mathcal{S}} \mathrm{cap}(C) - 1$, and choose a minimal nonempty such $\mathcal{S} \subseteq \mathcal{P}$. Every link of $\mathcal{S}$ in $H$ outside $E_{\mathrm{in}}(\mathcal{S})$ lies in $E(H) \setminus E(L)$ and therefore meets $\mathcal{S}$ only at vertices of $U \cap V(\mathcal{S})$.
- If $U \cap V(\mathcal{S}) = \emptyset$, then $L_H(\mathcal{S}) = E_{\mathrm{in}}(\mathcal{S})$, contradicting Lemma 4.1 ($|L_H(\mathcal{S})| \ge 1 + \sum_{C \in \mathcal{S}} \mathrm{cap}(C)$).
- Otherwise pick a vertex $u \in U \cap V(\mathcal{S})$ lying in some piece $C^* \in \mathcal{S}$. Add a single virtual link $e_u$ incident only to $C^*$ at $u$, and set $F^* := E_{\mathrm{in}}(\mathcal{S}) \cup \{e_u\}$. Then $|F^*| = |E_{\mathrm{in}}(\mathcal{S})| + 1 \le \sum_{C \in \mathcal{S}} \mathrm{cap}(C)$. For every nonempty $F \subseteq F^*$, letting $\mathcal{T} = \mathcal{S} \setminus \mathcal{N}(F)$: if $\mathcal{T} = \emptyset$ then $|F| \le |F^*| \le \sum_{C \in \mathcal{N}(F)} \mathrm{cap}(C)$; if $\mathcal{T} \ne \emptyset$ and $\mathcal{T} \subsetneq \mathcal{S}$, then $E_{\mathrm{in}}(\mathcal{T}) \subseteq F^* \setminus F$, so minimality of $\mathcal{S}$ gives $|F^*| - |F| \ge |E_{\mathrm{in}}(\mathcal{T})| \ge \sum_{C \in \mathcal{T}} \mathrm{cap}(C)$ and hence $|F| \le \sum_{C \in \mathcal{N}(F)} \mathrm{cap}(C)$. By Hall's theorem, all links of $F^*$ can be assigned to incident pieces in $\mathcal{S}$ respecting capacities.

Now take a minimum transversal $T$ of $L$ (size $\tau(L)$). Since $x \in U$ is unavailable in $L$, $x \notin T$. Every edge of $L$ outside $\bigcup_{C \in \mathcal{S}} E(C) \cup E_{\mathrm{in}}(\mathcal{S})$ is disjoint from $\bigcup_{C \in \mathcal{S}} V(C)$ (because the pieces $C \in \mathcal{S}$ are connected components after deleting $x$ and the $r$ redundant edges). Replacing $T \cap V(C)$ on every $C \in \mathcal{S}$ by a minimum transversal $T_C$ of $C$ covering all links of $F^*$ assigned to $C$ produces a transversal $T'$ of $L$ of size $|T'| \le |T| = \tau(L)$ that contains $u \in U$ (via $e_u$), contradicting that every vertex of $U$ is unavailable in $L$. $\square$

---

## 5. The Subcubic Transversal Theorem ($42\tau \le 10n + 9m + 7$) and Exceptional-Edge Extension

In this section we work with finite linear triple systems of maximum degree at most 3. We first prove the ordinary $F_7$-free theorem (Theorem 5.1) without invoking the 33-coefficient inequality, and then extend it to designated exceptional edges (Theorem 5.2).

**Theorem 5.1 (Subcubic Bound).** *Every connected critical linear $F_7$-free triple system $H$ of maximum degree at most 3 with at least one edge and at least one vertex of degree less than 3 satisfies*
$$V_{42}(H) := 42\tau(H) - 10n(H) - 9m(H) \le 7, \qquad \text{equivalently } s(H) := 10n(H) + 9m(H) + 7 - 42\tau(H) \ge 0.$$

### 5.1 Bookkeeping, Deletion Formulas, and Contact Tests

Assume Theorem 5.1 fails, and let $H$ be a counterexample with the minimum number $M$ of edges ($V_{42}(H) \ge 8$, $s(H) \le -1$). Any nontrivial connected component of a proper subsystem of a connected subcubic system must meet a removed edge and therefore has a noncubic vertex; hence Theorem 5.1 holds for all proper nontrivial connected critical subsystems.

When we delete $q$ vertices incident with $d$ edges from a connected system $J$, with transversal drop $t = \tau(J) - \tau(J')$, and then remove $r$ further redundant edges without changing $\tau$ to reach criticality, leaving $i$ isolated vertices and nontrivial connected critical pieces $C_j$, let $E := d + r$ be the total number of removed edges. Counting vertices, edges, and transversals yields the fundamental weight identity:
$$\sum_j V_{42}(C_j) = V_{42}(J) + 10q + 9E + 10i - 42t, \tag{5.1}$$
or in terms of slack $s = 7 - V_{42}$ and $W := \sum_j V_{42}(C_j)$:
$$s(J) = 7 + 10q + 9E + 10i - 42t - W \quad \text{(with } s(J_{\text{before } r}) = 7 + 9r + 10i - W \text{ when } q = 0\text{)}.$$

**Unavailable-point slack bound.** If a connected critical subcubic system $J$ (with at most $M$ edges) has an unavailable vertex $x$ of degree $d$, deleting $x$ gives $q = 1, t = 0$. Every positive-weight piece has at least one slot (capacity $\ge 1$) and weight at most 7, so by Lemma 4.1, $W \le 7(E - 1)$. By (5.1),
$$s(J) = 7 + 10 + 9E + 10i - W \ge 17 + 9E - 7(E - 1) = 24 + 2E \ge 26.$$

**First Induction (Slack $\le 1$ Structure).** We prove by induction on edge count (up to $M - 1$, and later to $M$) that every connected critical system $J$ with $s(J) \le 1$ (i.e. $V_{42}(J) \ge 6$) has no leaf and has every pair compatible.
- For smaller pieces in this induction, any piece of weight 6 or 7 has capacity 2 (two slots), while any positive-weight piece of capacity 1 has weight at most 5. Hence every positive-weight piece contributes at most 5 per slot (and at most 7 total). On 1, 2, 3 slots the maximum total weights are 5, 10, 15 (and at most 7 or 12 if a 2-slot piece is present).
- Deleting 1 point ($q = 1, t \le 1$) or 2 incompatible points ($q = 2, t \le 1$) gives $W \le 5(E - 1)$ by Lemma 4.1, hence by (5.1):
  $$s(J) \ge 4E - 20 + 10i \quad (q = 1), \qquad s(J) \ge 4E - 10 + 10i \quad (q = 2). \tag{5.2}$$
- **Immediate consequences of (5.2):**
  1. For $s(J) \le 8$, two leaves cannot share an edge outside a single triple $S = \{012\}$: deleting their third vertex gives $i \ge 2$ and $E \ge 2$ (as $J \ne S$ is connected); by (5.2), $8 \ge 4E - 20 + 20 = 4E$ forces $E = 2$, so at most 1 edge can meet any remaining piece, giving $W \le 0$ and $s(J) = 7 + 10 + 18 + 20 - 42 - W \ge 13 > 8$, contradiction.
  2. For $s(J) \le 1$, a cubic point cannot have a leaf neighbor (deleting it gives $i \ge 1, E \ge 3$, so $s \ge 4(3) - 20 + 10 = 2 > 1$). For $s(J) \le 1$, an incompatible pair satisfies $4E + 10i \le 11$, so $E \le 2$, forcing an incompatible pair to involve a leaf. Thus excluding leaves at $s \le 1$ automatically proves all pairs are compatible at $s \le 1$.

**Two-edge contact test.** Let $B$ be a smaller connected critical piece with at most $M - 3$ edges. Suppose a noncubic point $y$ is incompatible with two distinct nonadjacent noncubic points $a, b$. Add fresh points $v, z$ and edges $vab, vyz$ to form $B'$. Peeling $vyz$ at $z$ and $vab$ at $v$ shows $B'$ stays linear, subcubic, $F_7$-free, and noncubic. Adding $v$ raises $\tau$ by at most 1; incompatibility of $(y, a)$ and $(y, b)$ prevents a cover of size $\tau(B)$, so $\tau(B') = \tau(B) + 1$ and $s(B') = s(B) - 4$. Both added edges are critical by availability of $y, a, b$ (as $s(B) < 26$). If $B'$ were not critical, removing $r \ge 1$ redundant edges from $B$ leaves a piece containing the two new edges (weight $\le 7$) plus other pieces touching only the $r$ links back in $B$ (weight $\le 7(r - 1)$), so $s(B') \ge 7 + 9r - 7 - 7(r - 1) = 7 + 2r \ge 9$, impossible whenever $s(B) \le 8$ (which gives $s(B') \le 4$). Thus for $s(B) \le 5$, $B'$ is critical with a leaf $z$ and $s(B') \le 1$, contradicting the first induction.

From the two-edge test through $s \le 5$:
1. **No common incompatible pair ($s \le 5$):** Two noncubic points $x_1, x_2$ cannot share two distinct common incompatible noncubic partners $y_1, y_2$ outside $S$. By the two-edge test, $x_1 \sim x_2$ and $y_1 \sim y_2$. Since $B \ne S$ forbids two leaves on a common edge, at least one of $\{x_1, x_2\}$ (say $x_2$) and at least one of $\{y_1, y_2\}$ (say $y_2$) are nonleaves of degree 2. If $x_1$ is a leaf, then $x_1$ shares its unique edge with $x_2$ and (since $x_1, x_2$ cannot both be leaves) deleting the incompatible pair $\{x_2, y_2\}$ isolates $x_1$ while removing $E \ge 3$ edges, contradicting (5.2) ($s \ge 4(3) - 10 + 10 = 12 > 5$). By symmetry none of $x_1, x_2, y_1, y_2$ is a leaf; all four have degree 2. For every cross pair $(x_i, y_j)$, (5.2) gives $4E - 10 \le 5 \implies E \le 3$, forcing $x_i \sim y_j$. Thus $x_1, x_2, y_1, y_2$ are four pairwise adjacent degree-2 points; the two edges through $x_1$ must contain the other three, so deleting one neighbor on each edge of $x_1$ deletes an incompatible pair while isolating $x_1$, contradicting (5.2).
2. **Three pairwise incompatible noncubic points force a single triple $S$ (proved first for $s \le 5$, then extended to $s \le 7$ in Section 5.3):** For $s \le 5$, the two-edge test forces all three points to be pairwise adjacent; outside $S$, they cannot include a leaf (which would be isolated on deleting the two nonleaves), so all three are degree-2 points on a common edge. Deleting two of them ($q = 2, d = 3, t = 1$) gives $W \ge 9E - 15 - s + 10i$, which even for any $s \le 7$ forces $i = 0$ and $E \in \{3, 4\}$ (all pieces available since an unavailable point costs $\ge 19$ in negative weight). For $E = 3$, $W \ge 5$ leaves 1 piece (slack $\le 2$, prescribe the third point while hitting another removed edge via the two-edge test) or 2 pieces (take a contact in the opposite piece). For $E = 4$, $W \ge 14$ forces three 1-slot pieces; the two pieces away from the third point meet all 3 links other than the common edge (each $\ge 2$), so assigning the redundant edge to one and a removed edge to the other covers all edges with the third point prescribed, contradicting incompatibility.

### 5.2 Eliminating Leaves at Slack $\le 1$ and Describing Pieces Through Slack $4$

Let $J$ have $s(J) \le 4$ (with $s \le 1$ during the first induction) and a leaf $z$ on $zuv$ where $u, v$ have degree 2 (forced at $s \le 1$). Let the other edges at $u, v$ be $uab, vcd$, let $U = \{a, b, c, d\}$ (size 3 or 4), and let $L = J - \{z, u, v\}$. Deleting $z, u, v$ drops $\tau$ by exactly 2 (a drop of $\le 1$ gives $s(L) \le s - 15$, while strict matching on $r + 2$ links gives $s(L) \ge 2 + 4r$), so $s(L) = s + 27$ and every $x \in U$ is unavailable in $L$. Some $x \in U$ is non-isolated (else $s(L) \ge 37$). Deleting such an $x$ from $L$ ($q = 1, t = 0$) and reducing to criticality gives by Corollary 4.2 and (5.1):
$$W = 9E - 10 - s + 10i \le 5E \implies 4E + 10i \le 10 + s. \tag{5.3}$$
At $s \le 1$, (5.3) forces $i = 0$ and $E \le 2$. At $s \le 4$, (5.3) allows $E \le 3$, and $i = 1$ only at $s = 4, E = d = 1$.

- **Case A: Degree-2 deletion in $L$ with $E = 2, i = 0$.** Here $K = L - x$ is critical with $W = 8 - s \ge 4$.
  - With **two pieces**, both have 1 slot and slacks summing to $s + 6$. At $s \le 1$, both slacks lie in $[2, 5]$: a private pair lets the two-edge test prescribe a member of $U$ while hitting the links, and two crossing pairs force both pieces to be single triples (slack sum $8 > 7$), impossible! Thus at $s \le 1$, $K$ is a single piece of slack $s - 1 \le 0$, hence leafless by induction.
  - At $s \le 4$ with **two pieces** (slack sum $s + 6 \le 10$): one private pair in $A$ and one crossing pair to $B$ gives $s(A) \ge 6$ (two-edge test), so the augmented piece $A'$ has $s(A') = s(A) - 4 \le 4$ and $s(B) \le 4$, yielding **Operation Y** below. Two private pairs require slack sum $\ge 12 > 10$. Two crossing pairs give smaller slack $\le 5$ (single triple, slack 4) and other slack $\le 6$ (also single triple by the $s \le 7$ extension established inductively in Section 5.3), forcing $J$ to be the first 10-point system $T_1$ ($s = 2$).
- **Case B: Every member of $U$ is a leaf in $L$ (no isolate in (5.3)).** Then $L$ is connected (a leaf in a separate component would be redundant and yield an isolate). Adding a triple $f$ on three members of $U$ raises $\tau$ by 1 and gives $s(L + f) = s - 6 \le -2$. If $L + f$ were $F_7$-free, it would contradict minimality (and any reduction with $r \ge 1$ has $s \ge 7 + 9r - 7 - 5(r + 1) \ge -1$). Hence $f$ creates $F_7$: the three leaves share a common neighbor $h$ and their opposite ends form a triple $g$. Deleting $h$ and the three isolates gives $B$ with $s(B) \le s + 2 \le 6$ and $1 + 9r + 10i \le W \le 5(r + 3)$ (so $r \le 3$, all pieces available), and no two vertices of $g$ are compatible in $B$ (else prescribing them plus the third leaf contradicts unavailability in $L$). We force $r = 0$:
  - If $g$ survives in $B$, pieces away from $g$ touch at most $r + 1$ links, so $W \le 7 + 5r$, forcing $r \le 1$ and $i = 0$. At $r = 1$, a second piece hits the redundant edge (weight $\le 5$), so the piece of $g$ has weight $\ge 5$ (slack $\le 2$) and its pair test prescribes two points of $g$, contradiction.
  - If $g$ is among the $r$ removed edges, at most 3 pieces meet $g$ and the remaining pieces touch at most $r$ links (at most $r - 1$ pieces). At $r = 3$, demand $W \ge 28$ on at most 6 slots requires 6 one-slot pieces, impossible since at most $3 + 2 = 5$ pieces occur. At $r = 2$, $i = 0$ and demand $W \ge 19$: 1 piece on $g$ gives total weight $\le 7 + 5 = 12 < 19$; 2 pieces on $g$ require a third piece hitting the other removed edge (since 2 pieces give $\le 14$), letting the first two prescribe a point of $g$ each; 3 pieces on $g$ hit the other removed edge first and then prescribe points of $g$ in two free pieces. At $r = 1$, only pieces meeting $g$ occur (at most 3); $i = 1$ requires $W \ge 20$ on 4 slots (impossible on $\le 3$ pieces), and $i = 0$ gives $W \ge 10 > 7$, forcing $\ge 2$ pieces that prescribe points of $g$ on opposite sides.
  Thus $r = 0$, $B$ is connected with $s(B) \le 6$, and no two vertices of $g$ are compatible in $B$. At $s \le 1$, $s(B) \le 3 \le 5$ gives $B = S$ by Section 5.1; at $s \le 4$, $s(B) \le 6$ gives $B = S$ by the $s \le 7$ extension in Section 5.3. Hence $J$ is the second 10-point system $T_2$ ($s = 2$).
- **Case C: Every degree-2 deletion in $L$ leaves one leafless piece (the four-colour obstruction).** Here $|U| = 4$ (all degree 2 in $L$; at $s \le 1$, any two-piece split was ruled out, and at $s \le 4$ the single piece $K = L - x$ has slack $s(K) = s - 1 \le 3$: a leaf in $K$ cannot have slack $\le 1$ or odd slack 3 by the even-slack invariant below, and at slack 2 would violate property 1 of the prescription closure). Each triple of members of $U$ must create $F_7$ when joined by a new edge (by the same slack $s - 6 \le -2$ calculation as Case B). By **Lemma F3** (verified exhaustively in [verify_c5b_v2.py](file:///home/ntiruviluamala/math-wave/records/C_5b_v2/verify_c5b_v2.py); note that if two of the four colours had disjoint supports, any 3-colour triple containing both would have neither a 4-cycle nor a common degree-3 center, admitting zero cap options), there are exactly 6 unmarked four-colour 10-vertex, 8-edge patterns, each having 2 boundary vertices and a redundant edge upon deleting any of the 4 colour vertices, contradicting criticality of $K = L - x$. This closes the first induction ($s \le 1$ implies leafless and all pairs compatible).
- **Case D: Isolate in (5.3) ($s = 4, E = d = 1, i = 1$).** Here $W = 5$, leaving a single slack-2 piece; if the isolate pre-existed, the two-edge test prescribes a member of $U$; if removing $x$ created it, $L$ is a single triple attached at one vertex to the slack-2 piece, yielding Operation Y with $A = S$.
- **Case E: Three links in (5.3) ($E = 3, d = 2, r = 1$).** Here $W = 17 - s \ge 13$, forcing three 1-slot pieces with slack sum $4 + s \le 8$: two have slack 2 (incompatibility path of type `P`, `R`, or `Z`) and the third has slack $\le 4$ (at most 3 incompatibility paths `Q`, or a single triple `S`). By **Lemma F5** (verified over all 35,411 canonical `PPQ` orbits representing all 721,754 assignments and all 3,541 canonical `PPS` orbits representing all 36,960 assignments in [verify_c5b_v2.py](file:///home/ntiruviluamala/math-wave/records/C_5b_v2/verify_c5b_v2.py)), no assignment leaves at least two eligible members of $U$ while respecting criticality of uncontacted pieces.

### 5.3 Operations X, Y, Z, Prescription Closure, and the $s \in \{6, 7\}$ Extension

For a piece $J$ with $s(J) \le 4$ containing either a leaf adjacent to a cubic point or an incompatible degree-2 pair on a common edge, deleting the cubic neighbor (isolating the leaf) or the incompatible pair gives $E = 3, i \in \{1, 0\}$ and $W = 12 - s \ge 8 > 7$. Thus there are two 1-slot pieces $A, B$ with slack sum $s + 2 \le 6$ (each having slack $\in \{2, 4\}$). Both pairs of contacts must cross, producing **Operations X and Z** (adding two new points $z, x$ and three edges $zxy, xac, xbd$ for X, or $zxy, zac, xbd$ for Z with $a = b$ allowed when $a$ is a leaf). Together with **Operation Y** from Case A/D (identifying a leaf of $A$ with a noncubic point of $B$ and adding $zuv$ plus two crossing edges), every marked piece of slack $\le 4$ is built inductively from copies of the two tens $T_1, T_2$ (slack 2) and single triples $S$ (slack 4), with
$$s(J) = s(A) + s(B) - 2 = 2 + 2\ell,$$
where $k$ counts initial tens and $\ell$ counts initial single triples. In particular, every marked piece of slack $\le 4$ has **even slack** $s \in \{2, 4\}$, and $\ell \le 1$.

At slack 2 ($\ell = 0$), every marked piece has type `P` (leaf + two deg-2 neighbors), `R` (leaf + one deg-2 neighbor), or `Z` (two incompatible deg-2 points). We carry two invariants simultaneously through the induction on edge count:
1. **Finite prescription closure (Lemma F4):** Tracking up to 6 arbitrary ordinary noncubic points verifies (a) exact pair compatibility outside the designated marked incompatibilities, and (b) the two-disjoint-pairs property (any two disjoint pairs on noncubic points are jointly hit by minimum transversals missing at most one eligible noncubic point; verified on all three types `P`, `R`, `Z` across 196 closed records, 64 base witnesses from $T_1, T_2$, and 20,652 exact operation-closure witnesses in [verify_c5b_v2.py](file:///home/ntiruviluamala/math-wave/records/C_5b_v2/verify_c5b_v2.py)).
2. **Leaf + other-pair property at slack 2:** If a slack-2 piece $B'$ has a leaf $z$ and a degree-2 neighbor $v$ whose other edge is $vab$, then some minimum transversal of $B'$ contains $\{z, a, b\}$. *Proof by induction:* Verified directly on $T_1$ and $T_2$ in Lemma F4 (`verify_c5b_v2.py`). Operation Z creates no leaf. In Operation X, the new leaf $z$ lies on $zxy$ where $x$ is cubic and $y$ becomes degree 2 with its old leaf edge $yab$ from $A$ (type `P`, where $a, b$ are the contacts of $xac, xbd$): by pair compatibility in $A$ (Lemma F4), pick a minimum transversal $T_A$ of $A$ containing $\{a, b\}$ (covering $xac, xbd$) and any minimum transversal $T_B$ of $B$, so $T_A \cup T_B \cup \{z\}$ is a minimum transversal of $B'$ (size $\tau(A) + \tau(B) + 1$) containing $\{z, a, b\}$. In Operation Y, the new leaf $z$ lies on $zuv$ with degree-2 neighbors $u, v$ on $uab, vcd$, where $\{a, b\}$ and $\{c, d\}$ cross between $A$ and $B$ (say $a, c \in A$ and $b, d \in B$): since $a, c$ are non-identified contacts in $A$ (both incompatible with the identified leaf of $A$, hence compatible with each other if distinct by Lemma F4), pick a minimum transversal $T_A$ of $A$ containing $\{a, c\}$ and a minimum transversal $T_B$ of $B$ containing $b$ (covering $uab$ and $vcd$); then $T_A \cup T_B \cup \{z\}$ is a minimum transversal of $B'$ (size $\tau(A) + \tau(B) + 1$) containing $\{z, a, b\}$.

**Extension of "three pairwise incompatible noncubic points force $S$" to $s(B) \in \{6, 7\}$:** Suppose $B$ is a smaller critical piece with $s(B) \in \{6, 7\}$ and three pairwise incompatible noncubic points $y, a, b$ with $a, b$ nonadjacent. Form the two-edge augmentation $B' = B + vab + vyz$ (still critical since $s(B) \le 8$), which has a leaf $z$, degree-2 neighbor $v$ on $vab$, and $s(B') = s(B) - 4 \in \{2, 3\}$.
- If $s(B) = 7$, then $s(B') = 3$, contradicting the even-slack invariant $s \in \{2, 4\}$ on smaller pieces.
- If $s(B) = 6$, then $s(B') = 2$; by the leaf + other-pair property on $B'$, some minimum transversal $T'$ of $B'$ (size $\tau(B) + 1$) contains $\{z, a, b\}$. Since $z$ covers $vyz$ and $a, b$ cover $vab$, we must have $v \notin T'$ (otherwise $T' \setminus \{z\}$ covers $B'$ with size $\tau(B)$, impossible). Thus $T' \setminus \{z\}$ is a minimum transversal of $B$ containing $\{a, b\}$, contradicting incompatibility of $(a, b)$!

Therefore all three points are pairwise adjacent even for $s(B) \in \{6, 7\}$, and the deletion argument in Section 5.1 (already valid for all $s \le 7$) forces $B = S$.

### 5.4 Cubic Deletion and Direct Elimination of All Four $(k, \ell)$ Families

Returning to the minimal counterexample $H$ ($V_{42}(H) \ge 8$, minimum degree 2 by the first induction): delete any cubic vertex $x$ ($q = 1, t = 1$). By (5.1) and Lemma 4.1,
$$W \ge 9E - 24 + 10i, \qquad W \le 5(E - 1) \implies 4E + 10i \le 19 \implies i = 0, \; E \in \{3, 4\}.$$
- First note that no remaining piece $B$ can have exactly 2 incidences with the removed edges: its two contacts would be incompatible (else $B$ covers both, contradicting criticality), $B \ne S$ since $H$ has no leaves, and replacing $B$ by a single triple on its two contacts plus a fresh leaf changes $V_{42}$ by at least $3 - 5 = -2$, yielding a smaller noncubic system of weight $\ge 6$ (slack $\le 1$) with a leaf, impossible (and if the new triple is redundant, removing it and the leaf leaves slack $\le -18$ on at most 2 components).
- If $E = 4$, then $W \ge 12$ on 3 slots:
  - With **two pieces**, there is one 2-slot piece $A$ (weight $\le 7$) and one 1-slot piece $B$ of slack 2 (weight 5, type `P`, `R`, or `Z`). By the 2-incidence exclusion, $B$ has at least 3 contacts across the 4 links. If $B$ has a private pair, the two-edge test allows $B$ to hit the private pair plus a second link while $A$ hits the remaining two links. If all links to $B$ cross to $A$, then since the incompatibility graph of `P`, `R`, or `Z` is triangle-free, among the $\ge 3$ contacts of $B$ two lie on a compatible pair of $B$, so $B$ hits those two links and $A$ (2-slot) hits the other two, contradicting criticality.
  - With **three pieces**, their slacks sum to $\le 9$. Either the pieces jointly cover the 4 links (via the two-edge test or common-partner exclusion), or two pieces must have three pairwise incompatible contacts and hence be single triples (slack sum $\ge 4 + 4 + 2 = 10 > 9$). Both contradict criticality.
- Thus $E = 3$ and $H - x$ is critical. Two pieces have slack sum $\le 11$ and 3 incidences each: one crossing link requires slack $\ge 6$ on each side (sum $\ge 12$); three crossing links force two single triples (smaller slack $\le 5 \implies S$, other slack $\le 7 \implies S$ by Section 5.3), forming $F_7$ with the three spokes.
- Therefore, **every cubic deletion $H - x$ is connected and critical** with slack $s(H - x) = s(H) + 5 \le 4$. In particular, $H - x$ has at most 2 leaves (cannot be $S$ with 6 contacts), so **every cubic vertex of $H$ has at most 2 degree-2 neighbors**.

Now pick a cubic vertex $x$ adjacent to a degree-2 vertex of $H$. Then $J = H - x$ has a leaf and $s(J) \le 4$, so $J$ is a $(k, \ell)$-tree with $\ell \le 1$. By **Lemma F2**, the 7 interior vertices $\{3, \dots, 9\}$ of each initial ten $T_1$ or $T_2$ are untouched by X, Y, Z, and contain a cubic vertex (vertex 4 in $T_1$, vertex 6 in $T_2$) having 4 or 5 degree-2 neighbors inside that interior. Since every cubic vertex of $H$ has at most 2 degree-2 neighbors, at least 2 contacts of $x$ must lie in each interior, plus at least 1 contact must be a leaf of $J$ (outside all interiors). Since $x$ has 6 contacts total:
$$2k + 1 \le 6 \implies k \le 2.$$
Together with $\ell \le 1$ and $J \ne S$, the only possible pairs are $(k, \ell) \in \{(1, 0), (1, 1), (2, 0), (2, 1)\}$!

**Crucial simplification (eliminating `THIRTY-THREE.md`):** By **Lemma F6** in [verify_c5b_v2.py](file:///home/ntiruviluamala/math-wave/records/C_5b_v2/verify_c5b_v2.py), we exhaustively generate and test **all four** families directly:
- $(k, \ell) = (1, 0)$: 2 graphs $(10, 7, 4)$, 0 allowed cubic restorations;
- $(k, \ell) = (1, 1)$: 80 unique graphs $(15, 11, 6)$, 0 allowed cubic restorations;
- $(k, \ell) = (2, 0)$: 32 unique graphs $(22, 17, 9)$, 0 allowed cubic restorations;
- $(k, \ell) = (2, 1)$: 4,984 unique graphs $(27, 21, 11)$ (3,232 with 1 leaf, 1,752 with 2 leaves), 0 allowed cubic restorations (certified by exact size-11 transversal hitting bases verified edge-by-edge).

No valid restoration defeats $\tau(H) = \tau(J) + 1$, contradicting the existence of $H$. This proves **Theorem 5.1**. $\square$

### 5.5 Theorem 5.2 (Exceptional-Edge Extension)

**Theorem 5.2.** *In a connected critical linear triple system of maximum degree at most 3, designate $b \ge 0$ exceptional edges so that every copy of $F_7$ contains at least one exceptional edge. Set $Z_{42} := V_{42} - 4b = 42\tau - 10n - 9m - 4b$.*
1. *If the system has an edge and a vertex of degree less than 3, then $Z_{42} \le 7$.*
2. *If the system is cubic (all degrees 3) and $b \ge 1$, then $Z_{42} \le 8$.*

*Proof.* First prove (1) by minimal edge count $M$, using slack $s = 7 - Z_{42}$ and adding $+4j$ to the right side of (5.1) whenever $j$ exceptional edges are removed. The key extra invariant in the two inductions ($s \le 1$ and the $s \le 4$ description of marked pieces) is that **every described marked piece of slack $\le 4$ has $b = 0$ (all edges ordinary)**.
- All 1-point and 2-point lower bounds gain $+4j \ge 0$.
- The two-edge test adds ordinary edges (peelable, creating no ordinary $F_7$).
- In the all-leaves and four-colour arguments, each attempted ordinary addition on 3 members of $U$ must create an **ordinary** copy of $F_7$ (giving the exact same ordinary witnesses as in Theorem 5.1 regardless of any exceptional edges elsewhere). Hence all single edges, tens, and link edges in the $s \le 4$ description are ordinary ($b = 0$).
- Assuming the minimal noncubic counterexample has $b \ge 1$ (else Theorem 5.1 applies), delete a cubic vertex adjacent to a degree-2 vertex: $\sum Z_i \ge 9E - 24 + 10i + 4j$ and $\sum Z_i \le 5(E - 1)$, so $i = 0$ and $E \in \{3, 4\}$.
  - A piece with 2 incidences has incompatible contacts and cannot be $S$ (no leaves in $H$); replacing it by an ordinary single triple on its contacts plus a fresh leaf yields weight $\ge 8 - 5 + 3 = 6$ (slack $\le 1$) with a leaf, impossible (and if redundant, removing the new edge leaves slack $\le -18$).
  - For $E = 4$, demand is $\ge 12 + 4j$ on 3 slots, so $j = 0$, closing identically to Section 5.4.
  - For $E = 3$ with 2 pieces, demand is $\ge 3 + 4j$ (slack sum $\le 11 - 4j$). One crossing pair needs slack $\ge 6$ each; three crossing pairs force two single triples (both ordinary since max slack $\le 7$) and $j = 0$ (else demand $\ge 7 > 3 + 3$), creating an ordinary $F_7$, contradiction.
  - Thus there is 1 critical piece $J$ with a leaf and weight $\ge 3 + 4j$. Since weight 7 with a leaf is impossible, $j = 0$, so $J$ has slack $\le 4$ and therefore $b(J) = 0$ by the description, contradicting $b(H) \ge 1$. This proves (1).

For (2), suppose $K$ is cubic with $b \ge 1$ and $Z_{42}(K) \ge 9$. Delete a vertex of an exceptional edge ($j \ge 1$). Every proper piece is noncubic, so (1) applies to all pieces! The demand is $\sum Z_i \ge 9 + 10 + 9E + 4 + 10i - 42 = 9E - 19 + 10i \le 5(E - 1)$, forcing $i = 0$ and $E = 3$, with $\sum Z_i \ge 8$. One piece is impossible (weight $\le 7$). Two pieces with 2 incidences fail by the same single-triple replacement; two pieces with 3 incidences each have slack sum $\le 14 - 8 = 6 < 8 = 4 + 4$, excluding both one and three crossing links. This proves (2). $\square$

---

## 6. Unrestricted-Degree Compression Theorem ($53\tau \le 13n + 11m + 7$)

**Theorem 6.1.** *Every connected critical system $H \in \mathcal{Q}$ with at least one edge satisfies*
$$W_{53}(H) := 53\tau(H) - 13n(H) - 11m(H) \le 7.$$

### 6.1 Decomposition and Minimal Counterexample

Write $D := n - m \ge 2$ and $p := 3n + 2m - 11\tau$. By Pan Arabica Systems [PA2026] (`PA757.sparse_inequality`), $p(Q) \ge 0$ for every $Q \in \mathcal{Q}$. Observe the exact identity
$$W_{53} = V_{42} - p.$$
In particular, Theorem 6.1 holds immediately for every subcubic $H \in \mathcal{Q}$ by Theorem 5.1 (since $D \ge 2$ forces a noncubic vertex, giving $V_{42} \le 7$ and $W_{53} = V_{42} - p \le 7$).

Assume Theorem 6.1 fails. Choose a counterexample $H \in \mathcal{Q}$ minimizing first the edge count $M = m(H)$ and second the number of **high** vertices (degree $\ge 4$). Then $W_{53}(H) \ge 8$ and $H$ contains at least one high vertex. Under vertex deletion ($q$ points, $E = d + r$ edges, $i$ isolates, transversal drop $t$):
$$\sum_j W_{53}(C_j) = W_{53}(J) + 13q + 11E + 13i - 53t. \tag{6.1}$$
Every smaller nontrivial connected critical piece has $W_{53} \le 7$, and every vertex in any piece of weight $\ge 0$ (and in $H$) is available (deleting an unavailable point gives $t = 0$, demand $\ge 13 + 11E > 7(E - 1)$).

### 6.2 One-Slot Bound and Contact Tests

**Claim 6.2.** *Every 1-slot piece $B$ of at most $M - 7$ edges has $W_{53}(B) \le 5$.*

*Proof.* By induction on edge count, suppose $W_{53}(B) \ge 5$ and delete two incompatible points ($q = 2, t \le 1$). By (6.1) and Lemma 4.1,
$$5 + 26 + 11E + 13i - 53 = 11E - 22 + 13i \le 5(E - 1) \implies 6E + 13i \le 17 \implies E \le 2, \; i = 0.$$
Hence every incompatible pair involves a leaf $z$ on an edge $zuv$. Replacing $z$ and $zuv$ by a copy of $T_1$ (identifying contacts $0, 1$ with $u, v$) changes $(n, m, \tau)$ by $(+7, +6, +3)$ and increases $W_{53}$ by
$$53(3) - 13(7) - 11(6) = 159 - 91 - 66 = +2.$$
By **Lemma F2**, $T_1$ has contact cost profile $(4, 4, 4, 5)$, criticality on every interior edge deletion, and neither $F_7$ nor $Q_8$ admits an edge partition sharing $\le 2$ vertices, so the replacement stays in $\mathcal{Q}$, stays connected and critical, and has at most $M - 7 + 6 = M - 1$ edges. If $W_{53}(B) \ge 6$, the replacement has weight $\ge 8$, contradicting minimality of $M$. $\square$

The same deletion inequality ($w + 11E - 27 + 13i \le 5(E - 1)$) holds for pieces of up to $M - 4$ edges (since $E \ge 3$ leaves pieces of $\le M - 7$ edges), yielding three contact tests for pieces with $\le M - 4$ edges and weight $w \ge 2$:
1. An incompatible pair with $E \ge 3$ has $E = 3, i = 0$ and leaves 2 pieces (demand $\ge 8 > 7$).
2. Outside a single triple $S$, no two leaves share an edge or a neighbor (deleting the neighbor gives $E \ge 2, i \ge 2$, demand $\ge 2 + 13 + 11E + 26 - 53 = 11E - 12 > 7(E - 1)$).
3. For $w \ge 3$, or $w = 2$ with $\le M - 9$ edges, no point $y$ is incompatible with two distinct nonadjacent points $a, b$: adding $vab, vyz$ ($+2n, +2m, +1\tau$) preserves $\mathcal{Q}$, raises $W_{53}$ by $53 - 26 - 22 = +5$, and stays critical (removing $r \ge 1$ redundant edges leaves weight $\le 7r$, forcing weight before reduction $\le -4r$). The resulting critical piece has weight $\ge 8$ (if $w \ge 3$) or weight 7 with a leaf and $\le M - 7$ edges (if $w = 2$), both impossible.

As in Section 5.1, test 3 implies both the **common-partner exclusion** and that **three pairwise incompatible points force a single triple $S$**.

### 6.3 Deleting a High Point: Forced $(A_x, B_x)$ Decomposition

Delete any high point $x$ of degree $d \ge 4$ from $H$ ($q = 1, t = 1$). By (6.1), the demand is $\ge 8 + 13 + 11E + 13i - 53 = 11E - 32 + 13i$. If $E \ge 5$, demand $\ge 23$ requires at least 4 pieces, each having $\le M - 8$ edges (so weight $\le 5$ per slot), contradicting $11E - 32 > 5(E - 1)$. Thus **$E = 4, i = 0$**: every high point has degree 4, and $H - x$ is critical with 2 or 3 components summing to
$$\sum_j W_{53}(C_j) = W_{53}(H) + 4 \ge 12. \tag{6.2}$$

- **Three pieces:** All three have 1 slot. Unless two are single triples, each has $\le M - 7$ edges (weight $\in [2, 5]$); a weight-2 piece forces two weight-5 pieces, each having $\ge 7$ edges by **Lemma F2** (unique small-edge weight-5 parameter $(10, 7, 4)$), so all pieces lie in the range of test 3. Contact counts $(2, 2, 4)$ allow the 4-contact piece to cover 2 links (leaving 1 each for the others). Counts $(2, 3, 3)$ with a private pair also cover all 4 links; with all pairs crossing, both 3-contact pieces are single triples, and the two incompatible contacts in the third piece $C_1$ are a leaf $z$ and its degree-2 neighbor $u$ on a leaf edge $zuv$. Here $\deg_{C_1}(z) = 1$, $\deg_{C_1}(u) = 2$ (so $\deg_{C_1 - z}(u) = 1$ and $\deg_H(u) = 3$), while $v$ is not incident to $x$ (so $\deg_H(v) = \deg_{C_1 - z}(v) + 1$). Deleting $x$, the two single triples, the four links through $x$, and the leaf $z$ (with edge $zuv$) removes 8 vertices, 7 edges, and 3 transversal points (since $x$, $z$, and the two triples have cost profile $(3, 3, 3, 4)$ on $\{u, v\}$); replacing them by $T_1$ with orientation **$0 \leftrightarrow v$ (degree 1 in $T_1$) and $1 \leftrightarrow u$ (degree 2 in $T_1$)** preserves $(n, m, \tau)$ and class $\mathcal{Q}$, leaves $\deg(v)$ unchanged, keeps $\deg(u) = 1 + 2 = 3$, and strictly reduces the number of high vertices (eliminating $x$ without creating any new high vertex), contradicting the choice of $H$.
- **Two pieces:** Neither can have $m \le 2$ (by **Lemma F2**, $m \le 2$ gives weight $\le 3$, leaving weight $\ge 9 > 7$ for the other!). Both have $\le M - 7$ edges, so by (6.2) and Claim 6.2 there is **one 2-slot piece $A_x$ of weight 7 and one 1-slot piece $B_x$ of weight 5**, with $W_{53}(H) = 8$!
  - By test 3 and single-triple exclusion, $B_x$ receives exactly 2 contacts $p, q$ on two crossing links $xap, xbq$, while $A_x$ receives two private pairs $P, Q$ and the two contacts $a, b$ (all 6 vertices of $P, Q, a, b$ distinct by linearity):
    $$xP, \qquad xQ, \qquad xap, \qquad xbq.$$
  - No minimum transversal of $A_x$ meeting both $P$ and $Q$ can contain $a$ or $b$.
  - By **Lemma F2** (small-edge uniqueness: $(10, 7, 4)$ is the unique weight-5 parameter for $m \le 7$, and no weight-7 parameter exists for $m \le 7$), $B_x$ has **exact parameters $(10, 7, 4)$** (any larger $B_x$ can be replaced by $T_1$ on contacts $0, 1$, contradicting minimality of $M$), and $A_x$ has at least 8 edges (hence $\ge 10$ points).
  - **Disjointness of the $B_x$'s:** A high point $y$ inside $B_x$ would leave at most 9 points outside the component of $x$ on deletion, impossible since both $A_y$ and $B_y$ have $\ge 10$ points. Neither $a$ nor $b$ can be high (deleting $a$ leaves only one link to $B_x$, redundant by availability). Hence for every other high point $y \ne x$, $B_x$ stays in $A_y$ and is vertex-disjoint from $B_y$.

### 6.4 Keeping Linearity Under Simultaneous Compression

Fix a high point $x$ and set $L := A_x + xP + xQ$. Then $\tau(L) = \tau(A_x)$ (by pair compatibility in $A_x$), and all three contacts $x, a, b$ with the rest of $H$ are unavailable in $L$ (as $x$ is redundant without $xap, xbq$, and $a, b$ cannot appear in a minimum transversal of $A_x$ hitting $P, Q$). Note $W_{53}(L) = 7 - 13 - 22 = -28$ and $m(L) = M - 9$.

Delete $a$ from $L$ ($q = 1, t = 0$) and reduce to criticality. By Corollary 4.2 and (6.1) (every piece has $\le M - 9$ edges, so weight $\le 5$ per slot):
$$-28 + 13 + 11E + 13i = 11E - 15 + 13i \le 5E \implies 6E + 13i \le 15 \implies E = 2, \; i = 0.$$
(Note $E \ge 2$ since $a$ has degree $\ge 2$ in the 2-slot piece $A_x$.) Thus $a$ has degree 2 in $A_x$, $L - a$ is critical, and its piece weights sum to $7$. Two pieces (each 1-slot, weight $\ge 2$, max 5) cannot prevent prescribing one of $\{x, b\}$: private pairs allow test 3, while two crossing pairs force two single triples (weight sum $6 < 7$). Therefore **$L - a$ is a single weight-7 leafless piece**, so every pair in $L - a$ is compatible. In particular:
1. **$a$ and $b$ are nonadjacent** (by symmetry $b$ also has degree 2 in $A_x$, and in $L - a$ the vertex $b$ cannot be a leaf).
2. **$a$ and $b$ are disjoint from the ten $B_y$ and outside contacts $\{a_y, b_y\}$ of every other high point $y \ne x$** (if $a$ were an outside contact of $B_y$, one of the two links to $B_y$ would survive alone in $L - a$ and be redundant by availability).

Hence, simultaneously for **every** high point $x$, we replace $B_x$ and its two crossing links $xap, xbq$ by a single designated **exceptional triple** $xab$. The exceptional triples are pairwise disjoint, linear with all retained ordinary edges, and preserve connectivity and criticality while decreasing $(n, m, \tau)$ by $(10, 8, 4)$ per high point (since the cost on $B_x$ plus its two crossing links is 4 if at least one of $\{x, a, b\}$ is picked, and 5 otherwise, matching the triple $xab$ plus 4!).

### 6.5 Final Diophantine Closure ($n_K + 40k = 88 \implies k = 2, n_K = 8 \implies Q_8$)

Let $K$ be the compressed system obtained from $H$ by compressing all $k \ge 1$ high points into $k$ pairwise disjoint exceptional triples. Then $K$ is connected, critical, linear, and subcubic (every high point had degree 4 and lost 2 edges while gaining 1). Every copy of $F_7$ in $K$ must use at least one exceptional edge (since the ordinary edges form a subhypergraph of $H \in \mathcal{Q}$). Each compression removes 10 vertices, 8 net edges, and 4 transversal points, so
$$n_K = n(H) - 10k, \qquad m_K = m(H) - 8k, \qquad \tau_K = \tau(H) - 4k,$$
$$D(K) = D(H) - 2k, \qquad V_{42}(K) = V_{42}(H) + 4k, \qquad Z_{42}(K) = V_{42}(K) - 4k = V_{42}(H).$$
Since $W_{53}(H) = 8$ and $p(H) \ge 0$ (by [PA2026]),
$$Z_{42}(K) = V_{42}(H) = W_{53}(H) + p(H) = 8 + p(H) \ge 8.$$
By **Theorem 5.2**, **$K$ must be cubic** ($m_K = n_K$), **$Z_{42}(K) = 8$**, and **$p(H) = 0$**!

Moreover, the $n_K - k$ ordinary edges of $K$ form a nonempty subhypergraph of $H \in \mathcal{Q}$, so hereditary sparsity requires $n_K - k \le n_K - 2$, i.e. **$k \ge 2$** (and disjointness of the $k$ exceptional triples requires $n_K \ge 3k$). Now substitute $(n(H), m(H), \tau(H)) = (n_K + 10k, n_K + 8k, \tau_K + 4k)$ into $p(H) = 0$ and $Z_{42}(K) = 8$:
1. $0 = p(H) = 3(n_K + 10k) + 2(n_K + 8k) - 11(\tau_K + 4k) = 5n_K + 2k - 11\tau_K \implies 11\tau_K = 5n_K + 2k$.
2. $8 = Z_{42}(K) = 42\tau_K - 19n_K - 4k \implies 42\tau_K = 19n_K + 4k + 8$.

Eliminating $\tau_K$ (multiplying (1) by 42 and (2) by 11):
$$42(5n_K + 2k) = 11(19n_K + 4k + 8) \implies 210n_K + 84k = 209n_K + 44k + 88 \implies n_K + 40k = 88.$$
Since $n_K \ge 3k$ and $k \ge 2$, we obtain $43k \le n_K + 40k = 88$, which forces **$k = 2$**, **$n_K = 8$**, and **$\tau_K = 4$** uniquely (verified in Lemma F7)!

Finally, $K$ is a cubic linear triple system on 8 vertices with two disjoint exceptional triples (say $012$ and $345$) and 6 ordinary triples. By linearity, each ordinary triple meets $\{0, 1, 2\}$ in at most 1 vertex and $\{3, 4, 5\}$ in at most 1 vertex, so it must contain at least one of the two remaining vertices $\{6, 7\}$. Since $\deg_K(6) + \deg_K(7) = 6$, each of the 6 ordinary triples contains **exactly one** of $\{6, 7\}$, one vertex of $\{0, 1, 2\}$, and one vertex of $\{3, 4, 5\}$. Thus vertices 6 and 7 are two centers each inducing a perfect matching on $\{0, 1, 2\} \times \{3, 4, 5\}$, and by linearity those two matchings are edge-disjoint (forming a 6-cycle). Hence the 6 ordinary triples of $K$ form a copy of $Q_8$ inside $H$ (verified for all 12 realizations in Lemma F7), contradicting $H \in \mathcal{Q}$.

This proves **Theorem 6.1** and the **Main Theorem**. $\square$

---

## 7. Exact Verification, Negative Controls, and Audit Gates

### 7.1 How to Reproduce

Run with warnings treated as errors (requires only Python 3.10+ standard library):
```bash
python3 -W error verify_c5b_v2.py
```

The verifier loads [c5b_v2_cert.json](file:///home/ntiruviluamala/math-wave/records/C_5b_v2/c5b_v2_cert.json) (3.14 MB) and executes:
- **Built-in Gate 2 Self-AST Audit** (zero floats, zero `assert` statements, zero raw `/` division, zero banned imports).
- **Lemma F1**: Exhaustive 729-case $Q_8$ exclusion (634 shared middles, 35 exact collision identities, 60 exact 4-point sum identities).
- **Lemma F2**: Exact verification of $T_1, T_2$ (linearity, Hall sparsity, $F_7/Q_8$-freeness, exact $\tau = 4$ with 33 and 32 minimum transversals, criticality, contact cost profile $(4, 4, 4, 5)$, interior degree-2 neighbors, 3-vertex partition connectivity of $F_7$ and $Q_8$, and small-edge uniqueness of $W_{53}$ for $m \le 7$).
- **Lemma F3**: Exhaustive unmarked four-colour enumeration (6 patterns, 2 boundary vertices each, redundant edge check on every colour deletion).
- **Lemma F4**: Zero-trust slack-2 prescription closure check (196 records, all pair and two-pair invariants, 64 base witnesses from $T_1, T_2$, and all 20,652 operation-closure permutation witnesses).
- **Lemma F5**: Exhaustive three-links elimination across all canonical piece-automorphism orbits (`PPQ`: 35,411 canonical orbits covering all 721,754 assignments; `PPS`: 3,541 canonical orbits covering all 36,960 assignments).
- **Lemma F6**: Independent generation and zero-trust cubic-restoration elimination across all four $(k, \ell)$ families: `(1,0)` (2 graphs), `(1,1)` (80 graphs), `(2,0)` (32 graphs), and `(2,1)` (4,984 graphs verified via exact size-11 transversal hitting bases checked edge-by-edge).
- **Lemma F7**: Exact Diophantine closure $n_K + 40k = 88 \implies (k, n_K, \tau_K) = (2, 8, 4)$ and exhaustive $Q_8$ check on all 12 realizations, plus exact rational comparison $29/53 - 6/11 = 1/583 > 0$.
- **9/9 Planted-Error Negative Controls** (`NC1` through `NC9`), confirming that corrupting any certificate layer (Q8 multiplier, Q8 coverage, $T_1$ edge swap preserving size, prescription invariant, prescription witness permutation, three-links conflict table, hitting-basis uncovered-edge swap preserving size 11, hitting-basis completeness, or negative-integer two's-complement bitmask bypass) is strictly rejected.

### 7.2 Gate 5 Edge-Case Taxonomy Sign-Off

1. **Boundary/empty sets**: For $N = 0$, $h(\emptyset) = 0 \ge 0$; for $1 \le N \le 3$ with $c = 0$, $h(A) = N \ge 29N/53$.
2. **Small-parameter regimes**: Single isolated progression $(3, 1, 1)$ gives $W_{53} = 3 \le 7$ and $h = 2 \ge (87 + 15)/53 = 102/53$. Small-edge uniqueness explicitly verified for all $1 \le m \le 7$ in Lemma F2 (including $(14, 7, 5)$ with $W_{53} = 6$, which forces $\ge 7$ leaves).
3. **Degenerate/isolated vertices**: Isolated vertices are tracked explicitly ($I = N - \sum n(C_i) \ge 0$) and never deleted from the Sidon subset; every original nontrivial component retains at least one critical component after redundant edge removal.
4. **Exact integer arithmetic (no rounding/float loss)**: All inequalities in the proof and in [verify_c5b_v2.py](file:///home/ntiruviluamala/math-wave/records/C_5b_v2/verify_c5b_v2.py) use exact `int` and `fractions.Fraction` arithmetic only, enforced at runtime by the built-in `self_ast_audit` (and independently confirmed with 0 violations by the external `ast-zero-float-check.py` auditor).
5. **Quantifier order and uniformity**: All inequalities hold uniformly for all finite $(4,5)$-sets $A \subset \mathbb{R}$ with no asymptotic threshold $N_0$.
6. **Symmetry reduction soundness**: In Lemma F5, the three pieces have independent label sets and the survival predicate is invariant under each piece's label automorphism group ($S_2$ on `P`, $S_3 \wr S_2$ on `Q`, $S_3$ on `S`); in Lemma F6, every hitting-basis cover is explicitly checked to be a nonnegative vertex-subset bitmask of $H$ of size 11 meeting all 21 edges, so covering all admissible triples with a subset of size-11 covers strictly implies covering them with the full set.
7. **Eliminated external gap**: No appeal to the unverified `THIRTY-THREE.md` (103M-case check); every finite case up to $(2, 1)$ and the Diophantine closure $n_K + 40k = 88$ are proved and machine-verified directly.

---

## 8. References

- **[GL95]** A. Gyarfas and J. Lehel, *Linear sets with five distinct differences among any four elements*, J. Combin. Theory Ser. B 64 (1995), 108-118.
- **[MT26]** J. Ma and Q. Tang, *Largest Sidon subsets in weak Sidon sets*, arXiv:2602.23282 (2026).
- **[EPD26]** Reader submission (ref. `7bkzb8`) on Erdos Problem #757, `erdosproblemaday.com/day/757-reader-five-ninths-refereed` (Oct 2026).
- **[OPL26]** C. Gilson (Open Problems Lab), *Lean 4 proofs for Erdos problem #757*, GitHub `kyleglsn22-spec/open-problems-lab`, commit `83a4440` (`Lab/Erdos757/FiveNinths.lean`, `Lab/Erdos757/LowerBound.lean`), registered as `PALOMAR-2026-11-30-000017 v2` (Nov 2026).
- **[Iqb2026n]** R. Iqbal, *Sidon subsets of $(4,5)$-sets: the constant is at least $7/13$*, GitHub `abdulrahimiqbal/verified-world-records`, commit `00d4e4a` (Dec 2026).
- **[S2026e]** R. Salavatov, *Independent replay of the Lean proof in [Iqb2026n]*, GitHub `fortunto2/erdos-757-sidon45`, tag `v1.7.0`, commit `3592523` (Dec 2026).
- **[PA2026]** Pan Arabica Systems, *A six-elevenths bound for Erdos problem 757*, Lean 4 formalization (`Formal757.lean`, theorem `PA757.sparse_inequality`), GitHub `PanoramicaSystems/erdos757-six-elevenths`, commit `8f4f3ed` (Dec 2026).
- **[S2026g]** R. Salavatov, *Independent replay of the Lean proof in [PA2026]*, GitHub `fortunto2/erdos-757-sidon45`, tag `v1.10.0`, commit `98d8971` (Dec 2026).
