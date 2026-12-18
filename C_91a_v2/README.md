# Certified Lower Bound for the Binary Edit Distance Constant: $C_{91} > 2750379154630848 / 10^{16} = 0.2750379154630848$

## 1. Main Theorem

Let $X_n, Y_n \in \{0, 1\}^n$ be independent uniformly random binary strings of length $n$, let $d_n = \mathrm{ed}(X_n, Y_n)$ denote their unit-cost Levenshtein (edit) distance, and let $C_{91} := \lim_{n \to \infty} \mathbb{E}[d_n] / n$ be the binary edit distance constant (Problem 91a of `teorth/optimizationproblems`).

**Theorem 1.**
$$C_{91} > \frac{2750379154630848}{10^{16}} = 0.2750379154630848.$$
More precisely, our exact rational enclosure proves
$$C_{91} \ge \ell_{\mathrm{lo}} \in (0.27503791546308482974,\; 0.27503791546308482975).$$

### Comparison with Prior Records

| Bound | Reference | Method | Gain of This Work |
| --- | --- | --- | --- |
| $0.27503791$ | `[Xu2026-91a]` published | $G_{(6,6,6)}$ direct ($\theta = 1$) | $+5.46308 \times 10^{-9}$ |
| $0.275037915252524819\dots$ | `[Xu2026-91a]` contraction | $G_{(6,6,6)}$ contraction with $L_n \ge n$ | $+2.10560 \times 10^{-10}$ |
| $0.275037915317408342\dots$ | `[Xu2026-91a]` longer paths | $G_{(6,6,6)}$ contraction with $L_n \ge 65n/64$ | $+1.45676 \times 10^{-10}$ |
| $0.2750379154435$ | `[Tir2026-91a]` live record | $G_{(6,6,6)} + G_{(3,3,3)}$ Jensen elimination (unrounded $\ldots 5443512943$) | $+1.95848 \times 10^{-11}$ |
| $0.27503791544353459$ | PR #1054 (`d3lefts`) | Re-tuned $G_{(3,3,3)}$ gap-rate potential ($+2.17 \times 10^{-14}$ over `[Tir2026-91a]`) | $+1.95502 \times 10^{-11}$ |
| **$0.2750379154630848$** | **This work** | **$G_{(6,6,6)} + G_{(4,4,4)}$ exact gap-rate certificate + Jensen elimination** | **Baseline** |

The effective gap-rate intercept $\gamma_{\mathrm{eff}}$ increases from $0.045998$ on $G_{(3,3,3)}$ to $0.050706$ on $G_{(4,4,4)}$ (a $+10.2\%$ relative improvement in the gap-rate lower bound), producing a gain over PR #1054 that is more than $900\times$ larger than PR #1054's gain over `[Tir2026-91a]`.

---

## 2. Setup and Inherited `[Xu2026-91a]` Contraction Inequality

For each pair $(X_n, Y_n) \in \{0, 1\}^n \times \{0, 1\}^n$, let $\pi(X_n, Y_n)$ be its unique canonical optimal alignment minimizing $(\mathrm{cost}, \mathrm{lex}(\mathrm{op}))$ under the operation order $\mathrm{diag} < \mathrm{del} < \mathrm{ins}$, as in `[Kaw2026-91a]` and `[Xu2026-91a]`. Since both strings have length $n$, the number of deletion columns in $\pi(X_n, Y_n)$ equals the number of insertion columns; let $g_n \ge 0$ denote this common gap count. Then $\pi(X_n, Y_n)$ has $n - g_n$ diagonal columns, $g_n$ deletion columns, and $g_n$ insertion columns, so its total column length is identically
$$L_n = n + g_n.$$

From `[Xu2026-91a]` (`certificate66.json`, commit `4a288bcb7281ad07b3d47254b5466a268129476f`), the complement-quotiented finite alignment frontier automaton $G_{(6,6,6)}$ (`986,095,236` states, `3,805,187,809` arcs, $32$ even Walsh supports per side) with exact rational parameters
$$x = \frac{109503325911791}{10^{14}}, \qquad t = \frac{51676780790085}{10^{14}}, \qquad u = \frac{100049887202287}{10^{14}}$$
admits a strictly positive integer potential $V$ at scale $B = 2^{48}$ satisfying
$$B V_i - \sum_{e: i \to j} u_e V_j \ge \frac{426809861160027173}{553133532799} V_i \qquad \text{for every reachable state } i.$$
Defining the exact rational contraction factor
$$\theta := 1 - \frac{426809861160027173}{553133532799 \cdot 2^{48}} = \frac{155693247835671540548778971}{155693248262481401708806144} \in (0, 1),$$
the real transfer matrix $T$ of $G_{(6,6,6)}$ satisfies $T V \le \theta V$ entrywise. Applying Proposition 1 (Prefix mass bound) of `[Xu2026-91a]` without relaxing $L_n = n + g_n$ to $n$ gives, for every $n \ge 1$,
$$2n \log x + \mathbb{E}[d_n] \log t - (n + \mathbb{E}[g_n]) \log \theta \le C_0 := \log \frac{V_o}{\min_i V_i}.$$
Since $-\log t > 0$ and $-\log \theta > 0$, rearranging yields
$$\mathbb{E}[d_n](-\log t) - \mathbb{E}[g_n](-\log \theta) \ge n(2\log x - \log \theta) - C_0. \tag{1}$$

---

## 3. Certified Gap-Rate Inequality on $G_{(4,4,4)}$

Consider the complement-quotiented finite alignment frontier automaton $G_{(4,4,4)}$ with lag limits $W_x = W_y = 4$ and Walsh history length $H = 4$. By Lemma 1 (One-sided soundness) and Sections 2.3 and 3.1 of `[Xu2026-91a]`, applied to the exact same canonical alignment rule $\pi(X_n, Y_n)$:

1. Every canonical optimal alignment $\pi(X_n, Y_n)$ survives $G_{(4,4,4)}$.
2. Distinct input pairs $(X_n, Y_n)$ map to distinct arc sequences from the empty root $o$.
3. Every even-size Walsh support $S \in \mathrm{supp}_4$ containing $0$,
   $$\mathrm{supp}_4 = \{\{0,1\}, \{0,2\}, \{0,3\}, \{0,1,2,3\}, \{0,4\}, \{0,1,2,4\}, \{0,1,3,4\}, \{0,2,3,4\}\}$$
   (bitmasks $3, 5, 9, 15, 17, 23, 27, 29$), defines an arc-additive increment $h_{e, s, S} \in \{-1, 0, +1\}$ that is invariant under bit complementation and sums along $\pi(X_n, Y_n)$ to $F_S(X_n)$ (for $s = x$) or $F_S(Y_n)$ (for $s = y$), with $\mathbb{E}[F_S] = 0$.

### Single-Side Exact Factorization and Closed-Set Certification

A state of $G_{(4,4,4)}$ prior to complement normalization is a pair $(s_0, s_1)$ of independent single-side frontier states $s_k = (K_k, R_k, b_k, f_{k,1}, f_{k,2}, f_{k,3}, f_{k,4})$, because each column's frontier update and Walsh increment on side $k$ depend only on $s_k$ and the incoming column, while complement normalization toggles both sides by a shared bit determined by the newest bit of side $0$ (or side $1$ when $K_0 = 0$). Exact reachability from the empty side root produces $9{,}563$ side-0 states ($4{,}782$ normalized representatives with $K_0 = 0$ or $b_0 \equiv 0 \pmod 2$) and $9{,}369$ side-1 states. The full reachable quotient graph $G_{(4,4,4)}$ has $1{,}667{,}660$ normalized states and $6{,}442{,}417$ directed arcs.

For positive rational parameters $x_1 > 1$, $t_1 \in (0, 1)$, $y_1 \in (0, 1)$, $u_1 > 0$, and $z_{x,S}, z_{y,S} > 0$ ($S \in \mathrm{supp}_4$), define the arc weight
$$w_e^{(1)} := \left(\frac{x_1}{2}\right)^{\ell_e} t_1^{c_e} y_1^{|\delta_e|} u_1^{\delta_e} \prod_{S \in \mathrm{supp}_4} z_{x,S}^{h_{e,x,S}} z_{y,S}^{h_{e,y,S}},$$
where $\ell_e \in \{1, 2\}$ is total bit consumption, $c_e \in \{0, 1\}$ is edit cost, $\delta_e \in \{+1, -1, 0\}$ is gap direction on $(\mathrm{del}, \mathrm{ins}, \mathrm{diag})$, and $|\delta_e| \in \{0, 1\}$ counts gap columns. Along $\pi(X_n, Y_n)$,
$$\sum_{e \in \pi} \ell_e = 2n, \qquad \sum_{e \in \pi} c_e = d_n, \qquad \sum_{e \in \pi} |\delta_e| = 2 g_n, \qquad \sum_{e \in \pi} \delta_e = 0.$$

We choose the exact rational parameters (common denominator $10^8$):
$$x_1 = \frac{110733665}{10^8}, \qquad t_1 = \frac{52866850}{10^8}, \qquad y_1 = \frac{75420172}{10^8}, \qquad u_1 = \frac{99730715}{10^8},$$
$$z_x = \frac{1}{10^8}(102702482, 101409715, 100619950, 100180608, 100366669, 99941152, 100134280, 99937760),$$
$$z_y = \frac{1}{10^8}(102694507, 101393555, 100619524, 100177262, 100370520, 99939871, 100133262, 99936660).$$

At binary scale $B_1 = 2^{34}$, `verify_c91a_v2.py` constructs both side automata from scratch, computes every upper-rounded exact integer arc weight $u_e^{(1)} = \lceil B_1 w_e^{(1)} \rceil$ in exact `Fraction` arithmetic, loads the $32$-bit integer potential $V^{(1)}$ from `cert_g444.zlib` (`5,706,093` bytes, SHA-256 `39cc15b980e8253b59c376c0b326afc7cdcfd5f5a71d43724395a3a633f038b5`), and checks on the finite set $S$ of $1{,}667{,}660$ listed normalized states:

1. **Root membership:** $o = (0, 0) \in S$ with $V_o^{(1)} = 3{,}015{,}958{,}736 > 0$.
2. **Strict positivity:** $1 \le V_i^{(1)} \le 3{,}028{,}913{,}663$ for every $i \in S$.
3. **Transition closure:** Every surviving transition $i \xrightarrow{e} j$ from any $i \in S$ lands in $j \in S$ ($6{,}442{,}417$ arcs checked, $0$ escapes). By induction on path length from $o$, every state reachable from $o$ in $G_{(4,4,4)}$ belongs to $S$.
4. **Strict row contraction:** For every $i \in S$,
   $$2^{34} V_i^{(1)} - \sum_{e: i \to j} u_e^{(1)} V_j^{(1)} \ge 9{,}370{,}396 > 0.$$

Since $B_1 w_e^{(1)} \le u_e^{(1)}$ for every arc $e$, it follows that $(T^{(1)} V^{(1)})_i < V_i^{(1)}$ at every reachable state $i$. Applying the prefix-free tree-unfolding mass bound (identical to `[Xu2026-91a, Proposition 1]` with $\theta = 1$) gives
$$1 \ge \mathbb{E}\!\left[x_1^{2n} t_1^{d_n} y_1^{2 g_n} \frac{V_{J_n}^{(1)}}{V_o^{(1)}} \prod_{S \in \mathrm{supp}_4} z_{x,S}^{F_S(X_n)} z_{y,S}^{F_S(Y_n)}\right].$$
Taking logarithms, applying Jensen's inequality, and using $\mathbb{E}[F_S] = 0$ yields, for every $n \ge 1$,
$$\mathbb{E}[d_n](-\log t_1) + \mathbb{E}[g_n](-2\log y_1) \ge 2n\log x_1 - C_1, \qquad C_1 := \log \frac{V_o^{(1)}}{\min_{i \in S} V_i^{(1)}}. \tag{2}$$

---

## 4. Exact Two-Variable Jensen Elimination

For any rational $r > 0$, writing $v = (r - 1)/(r + 1) \in (-1, 1)$, the alternating-free series
$$\log r = 2 \operatorname{atanh}(v) = \sum_{j=0}^{N-1} \frac{2 v^{2j+1}}{2j+1} + R_N, \qquad |R_N| \le \frac{2 |v|^{2N+1}}{(2N+1)(1 - v^2)},$$
yields rigorous exact rational enclosures (`N = 40` terms)
$$[A_{\mathrm{lo}}, A_{\mathrm{hi}}] \ni 2\log x, \quad [B_{\mathrm{lo}}, B_{\mathrm{hi}}] \ni -\log t, \quad [E_{\mathrm{lo}}, E_{\mathrm{hi}}] \ni -\log\theta,$$
$$[A_{1,\mathrm{lo}}, A_{1,\mathrm{hi}}] \ni 2\log x_1, \quad [B_{1,\mathrm{lo}}, B_{1,\mathrm{hi}}] \ni -\log t_1, \quad [D_{1,\mathrm{lo}}, D_{1,\mathrm{hi}}] \ni -2\log y_1,$$
with all twelve endpoints verified strictly positive.

Because $d_n \ge 0$ and $g_n \ge 0$, inequalities (1) and (2) imply the exact rational inequalities
$$\mathbb{E}[d_n] B_{\mathrm{hi}} - \mathbb{E}[g_n] E_{\mathrm{lo}} \ge n(A_{\mathrm{lo}} + E_{\mathrm{lo}}) - C_0,$$
$$\mathbb{E}[d_n] B_{1,\mathrm{hi}} + \mathbb{E}[g_n] D_{1,\mathrm{hi}} \ge n A_{1,\mathrm{lo}} - C_1.$$
Define the positive rational multiplier $\alpha_{\mathrm{lo}} := E_{\mathrm{lo}} / D_{1,\mathrm{hi}} > 0$. Multiplying the second inequality by $\alpha_{\mathrm{lo}}$ and adding to the first cancels $\mathbb{E}[g_n]$ identically:
$$\mathbb{E}[d_n]\bigl(B_{\mathrm{hi}} + \alpha_{\mathrm{lo}} B_{1,\mathrm{hi}}\bigr) \ge n\bigl(A_{\mathrm{lo}} + E_{\mathrm{lo}} + \alpha_{\mathrm{lo}} A_{1,\mathrm{lo}}\bigr) - \bigl(C_0 + \alpha_{\mathrm{lo}} C_1\bigr).$$
Dividing by $n(B_{\mathrm{hi}} + \alpha_{\mathrm{lo}} B_{1,\mathrm{hi}}) > 0$ and letting $n \to \infty$ yields
$$C_{91} \ge \frac{A_{\mathrm{lo}} + E_{\mathrm{lo}} + \alpha_{\mathrm{lo}} A_{1,\mathrm{lo}}}{B_{\mathrm{hi}} + \alpha_{\mathrm{lo}} B_{1,\mathrm{hi}}} > \frac{2750379154630848}{10^{16}} = 0.2750379154630848.$$

---

## 5. Independent Verification and Audit

Run the standalone pure-Python zero-float verifier:

```bash
python3 -W error verify_c91a_v2.py
```

### Verification Summary

- **Dependencies:** Python 3 standard library only (`ast`, `collections`, `fractions`, `hashlib`, `pathlib`, `struct`, `time`, `zlib`).
- **Zero-float AST audit:** Passes both its built-in `check_self_ast()` and external `ast-zero-float-check.py` with `0` violations (zero float/complex literals, zero `float()`/`round()` calls, zero `math`/`decimal`/`numpy`/`random` imports, zero raw integer-literal `/` divisions, zero `assert` statements).
- **Certificate:** `cert_g444.zlib` (`5,706,093` bytes, `5.44 MB`), SHA-256 `39cc15b980e8253b59c376c0b326afc7cdcfd5f5a71d43724395a3a633f038b5`.
- **Runtime:** `~11.8s` verification (`~12.5s` wall time under `python3 -W error`).
- **Soundness audit:** `110/110` deterministic binary pairs (including boundary cases $n = 0, 1, 2, 3, 4$, constant, alternating, identical, complementary, and `[Xu2026-91a]`'s Section 2 example plus $100$ LCG pairs of lengths $14$ to $20$) checked via independent Wagner-Fischer DP, step-by-step coupled-vs-factored transition equality, closed-set membership, and exact `Fraction` path-weight product identity. Additionally audited externally on all $5{,}461$ equal-length pairs for $n \in \{0, \dots, 6\}$ (exact prefix-free tree mass $\le 1$ and finite-$n$ Jensen margin $\ge 0$) and all $961$ unequal-length pairs in $\{0, \dots, 4\}^2$.
- **Planted-error negative controls (`8/8` rejected):**
  1. Overstated target (`CLAIMED_LB + 10^-16`) rejected.
  2. `[Xu2026-91a]` contraction alone (`use_gap=False`) rejected against `CLAIMED_LB`.
  3. `[Xu2026-91a]` longer paths ($\gamma = 1/64$) rejected against `CLAIMED_LB`.
  4. Overstated $x_1$ (`GAP_X + 10^-5`) rejected by exact integer row check.
  5. Corrupted root potential ($V_o^{(1)} = 0$) rejected.
  6. Closure break (removing a reachable state from $S$) rejected.
  7. Perturbed Walsh weight (`GAP_ZX[0] + 1/100`) rejected by exact integer row check.
  8. Out-of-domain parameter ($y_1 = 1$) rejected.

## References

- `[Kaw2026-91a]` Reid Ryo Kawane, *Prefix-Free Right-Congruent Frontier Certification for the Binary Edit Distance Constant ($C_{91} > 2729/10000 = 0.2729$)*, Zenodo, 15 Dec 2026, doi:10.5281/zenodo.25249430.
- `[Xu2026-91a]` Jiarui Xu, *Finite alignment frontiers for the binary edit distance constant*, 16 Dec 2026, commit `4a288bcb7281ad07b3d47254b5466a268129476f`.
- `[Tir2026-91a]` Nakul Tiruviluamala, *Exact Lower Bound for the Binary Edit Distance Constant ($C_{91} > 2750379154435/10^{13} = 0.2750379154435$) via $(3,3,3)$ Gap-Rate Certification and Two-Variable Jensen Elimination*, 17 Dec 2026, commit `102c7c604896f4347af29c8b54e8dfb38ec4ada5`.
