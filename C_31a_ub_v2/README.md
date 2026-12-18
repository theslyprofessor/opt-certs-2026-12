# Certified Upper Bound `C_31a < 0.8219629193816215` (Binary Chvatal-Sankoff Constant)

Exact zero-float rational certificate establishing:
$$C_{31a} = \gamma_2 \le \frac{2\log(2z) + 2^{-26}\Delta}{\log \lambda} < \frac{8219629193816215}{10^{16}} = 0.8219629193816215^*.$$

## Summary

- **Base automaton record (`[Tom2026]`):** `2*log(2z)/log(lambda)` in `[0.8219629194028559, 0.8219629194028560]` on Lueker's automaton $M_{13}$ (`z = 223/625`, `lambda = 8116075413730513074 / 2^64`).
- **Previous run-shortening records:**
  - `[Gu2026]`: `0.82196291938286845*` (`j_max = 6`, `Delta = 0.001101294918...`).
  - Live `[TirC31a2026]`: `0.8219629193816920*` (`j_max = 10`, `Delta = 0.001166116608...`).
  - Open PR `#1111` (`[TirC31a2026-v2]`): `0.8219629193816782*` (single-point split on `d = -11` with Lagrange perturbation, `Delta = 0.001166879120...`, gain `1.385 * 10^-14` over live).
- **New certified upper bound:** `0.8219629193816215*` (exact rational enclosure `[0.821962919381621482, 0.821962919381621483]`, `Delta in [0.001170001514697, 0.001170001514698]`).
- **Strict improvement:**
  - `>= 7.051 * 10^-14` over live `[TirC31a2026]` (`5.09x` the gain of PR `#1111` over live).
  - `>= 5.671 * 10^-14` over open PR `#1111` (`4.09x` PR `#1111`'s entire improvement).

## 1. Main Theorem

Let $X_n, Y_n \in \{0, 1\}^n$ be independent uniformly random binary strings, $L_n = \mathrm{LCS}(X_n, Y_n)$, and $C_{31a} = \gamma_2 := \lim_{n \to \infty} \mathbb{E}[L_n]/n$. All logarithms are natural.

**Theorem 1.** Let $h = 13$, $b = 2h - 1 = 25$, $k = 26$, and take the certified $M_{13}$ parameters of `[Tom2026]`:
$$z = \frac{223}{625}, \qquad \lambda = \frac{8116075413730513074}{2^{64}}, \qquad r = \frac{z^2}{\lambda(1 - z)}, \qquad q = \frac{z}{r},$$
$$\kappa_1 = 1 + z, \qquad \kappa_2 = \frac{1 + z - z^2}{1 - z}, \qquad \rho = \frac{\kappa_2}{\kappa_1} = \frac{1 + z - z^2}{1 - z^2}, \qquad v_* = \frac{q}{1 + z},$$
$$S_{\mathrm{eff}} = \sum_{j=1}^{10} v_*^j + \rho^{-1} v_*^{11} + \rho^{-2} v_*^{12}, \qquad \theta = q\big(q - (1 - q) S_{\mathrm{eff}}\big), \qquad H = \frac{1}{1 - r} - \frac{\theta}{1 - z}.$$
Then
$$C_{31a} \le \frac{2\log(2z) + 2^{-26}\Delta}{\log \lambda} < \frac{8219629193816215}{10^{16}} = 0.8219629193816215,$$
where
$$\Delta = \log\frac{H}{4r} + \sum_{d=1}^{\infty} \frac{\theta^d}{d(2 - q^d)} \in [0.001170001514697,\; 0.001170001514698].$$

## 2. Extended Chain Covering Lemma for $h \le p' < p < 2h - 1$

In `[Gu2026]` (Section 2), Operation 2 shortens a maximal $c$-run of $X_\pi$ having $p$ matches by deleting match blocks $h + 1, \dots, h + w$ ($w = p - p' \ge 1$) and replacing the gaps $d_i$ in blocks $p' - h + 2 \le i \le h$ by
$$e_i = \min(d_i, d_{i + w}).$$
Although `[Gu2026]` restricted Operation 2 to $p \ge b = 2h - 1$ so that the pairs $(i, i + w)$ would be disjoint, the automaton acceptance proof in Section 2 of `[Gu2026]` uses only $h \le p' < p$:
- Replacing $d_i$ by $e_i \le d_i$ during the first $h$ blocks preserves the DP edge invariant $W(a, h) + e \le F(\phi(a), J)$ and $W(h, b) + e \le F(I, \psi(b))$.
- At $t = p' - h$, every remaining old gap letter preceding match $a \in \{p' - h + 2, \dots, h\}$ is mapped to the suffix of the true gap $d_{a + w}$ before match $a + w$, which requires only $e_a \le d_{a + w}$.
- Since $p' \ge h$, we have $p' - h + 2 \ge 2$, so the first match block of the run is never modified.

Therefore, Operation 2 preserves acceptance by $M_h$ for **every** $h \le p' < p$, including $p < 2h - 1$.

**Lemma 2 (Overlapping-Chain Preimage Weight Bound).** Fix $h \le p' < p$ with $w = p - p' \ge 1$ and $p' < b = 2h - 1$. Let $j = b - p'$ be the number of modified gaps, and write $j = q_0 w + r_0$ with $0 \le r_0 < w$. The $j$ modified indices $\{p' - h + 2, \dots, h\}$ partition into $w$ disjoint residue-class chains modulo $w$: $r_0$ chains of length $q_0 + 1$ and $w - r_0$ chains of length $q_0$, each terminating in a unique deleted block in $\{h + 1, \dots, h + w\}$.

For a chain of length $2$ ($e_0 = \min(x_0, x_1)$ and $e_1 = \min(x_1, x_2)$ with fixed $e_0, e_1 \ge 0$):
$$\sum_{\substack{x_0, x_1, x_2 \ge 0 \\ \min(x_0, x_1) = e_0,\; \min(x_1, x_2) = e_1}} z^{x_0 + x_1 + x_2 - e_0 - e_1} \le \frac{1 + z - z^2}{(1 - z)^2} = \frac{\kappa_2}{1 - z}.$$

*Proof.*
- **Case 1 ($e_0 = e_1 = e$):** Splitting $x_1 = e$ (where $x_0, x_2 \ge e$ are free) and $x_1 \ge e + 1$ (which forces $x_0 = x_2 = e$) gives
  $$z^e\left(\frac{1}{(1 - z)^2} + \frac{z}{1 - z}\right) = z^e \frac{1 + z - z^2}{(1 - z)^2} \le \frac{1 + z - z^2}{(1 - z)^2}.$$
- **Case 2 ($e_0 > e_1$):** Since $x_1 \ge e_0 > e_1$, the condition $\min(x_1, x_2) = e_1$ forces $x_2 = e_1$, reducing the sum to
  $$\sum_{\min(x_0, x_1) = e_0} z^{x_0 + x_1 - e_0} = z^{e_0} \frac{1 + z}{1 - z} \le \frac{1 - z^2}{(1 - z)^2} < \frac{1 + z - z^2}{(1 - z)^2}.$$
- **Case 3 ($e_1 > e_0$):** Symmetric to Case 2 by reversing $(x_0, x_1, x_2)$. $\square$

Applying Lemma 2 at $h = 13, b = 25$ to the two coupled transitions:
1. $p = 24 \to p' = 14$ ($d = -1 \to d' = -11$, $w = 10, j = 11 \implies q_0 = 1, r_0 = 1$): one length-2 chain $\{3, 13, 23\}$ and nine length-1 chains $\{4, 14\}, \dots, \{12, 22\}$, giving preimage ratio at most
   $$W(24 \to 14) = r^{10} \kappa_1^9 \kappa_2 = \rho\,[r(1 + z)]^{10}.$$
2. $p = 23 \to p' = 13$ ($d = -2 \to d' = -12$, $w = 10, j = 12 \implies q_0 = 1, r_0 = 2$): two length-2 chains $\{2, 12, 22\}, \{3, 13, 23\}$ and eight length-1 chains $\{4, 14\}, \dots, \{11, 21\}$, giving preimage ratio at most
   $$W(23 \to 13) = r^{10} \kappa_1^8 \kappa_2^2 = \rho^2\,[r(1 + z)]^{10}.$$

## 3. Coupled Partial-Order Redistribution on All 12 Negative Columns

Take $\mathcal{D} = \{(d, s) \in \mathbb{Z}^2 : d \ge -12,\; s \ge 0,\; d + s \ge 1\}$ with $t = d + s - 1 \ge 0$ and $\mu(d, s) = A_d z^s$, where
$$A_d = r^d\ (d \ge 0), \qquad A_{-j} = [r(1 + z)]^{-j}\ (1 \le j \le 10),$$
$$A_{-11} = \rho^{-1} [r(1 + z)]^{-11}, \qquad A_{-12} = \rho^{-2} [r(1 + z)]^{-12}.$$
Allow downward moves $(d, s) \to (d', s')$ whenever $s' \le s$ and one of:
- $d' = d$ (Operation 1),
- $d \ge 0$ and $-12 \le d' < d$ (Operation 2 from $p \ge 25$),
- $(d, d') \in \{(-1, -11), (-2, -12)\}$ (Extended Operation 2).

This relation is transitive (a genuine partial order on $\mathcal{D}$), and every allowed edge satisfies $A_d / A_{d'} \ge W(p \to p')$, with exact equality on $(-1, -11)$ and $(-2, -12)$.

On each diagonal $d + s = 1 + t$, $\sum_{d + s = 1 + t} \mu(d, s) = \frac{r}{1 - q} r^t (1 - \theta q^t)$. Setting $P_t = 2^{-(t+1)}$, $Q_t = r^t (1 - \theta q^t)/H$, $g_t = P_t / Q_t$, and $f_t = g_t - 1$:
- $\sum_{\mathcal{D}} \mu f_t = 0$, $f_0, f_1, f_2 < 0 < f_3 < \dots$ (certified via $\theta q^2 (1 - 2z) < 1 - 2r$), and $Z(0) < 0, Z(1) < 0 < Z(2), Z(3), \dots$.
- Prefix extension holds automatically: $g_0 < 1$ and $g_t / g_{t - 1} < 1/(2r) < 1/(2z)$ for all $t \ge 1$.
- Operation 1 handles $p < 13$ directly since $Z(0) < 0$.
- For any upper set $\mathcal{U} \subseteq \mathcal{D}$, the quantile reduction on $\{d \ge 1, 0 \le s < l\}$ of `[Gu2026]` (Section 4) applies verbatim because the new edges lie strictly inside $d < 0$. In the non-trivial case ($d = 0$ takes $s \ge l = m + 1$, $m \ge 0$), each negative column $d = -j$ takes a tail $s \ge s_j \ge \max(l, j + 1)$ subject to the coupling constraints
  $$s_1 \le s_{11} \qquad \text{and} \qquad s_2 \le s_{12}.$$
  For $m \ge 14$, every column satisfies $m - j \ge 2$, so $Z(m - j) > 0$ and $B(m) > 0$, making $\sum_{\mathcal{U}} \mu f_t > 0$ trivially. For $m = 0, \dots, 13$, exact rational arithmetic certifies that the minimum over all valid coupled tail assignments is strictly positive (minimum slack $\ge 0.00523426$ at $m = 0$; slack $\ge 0.0321$ at $m = 10$).

By Hall's theorem and Jensen's inequality (Section 5 of `[Gu2026]`), Theorem 1 follows. $\square$

## 4. Verification

Run the standalone pure-Python 3 stdlib zero-float verifier (`~1.8s`, zero warnings, zero external dependencies):

```bash
python3 -W error verify_c31a_ub_v2.py
```

Files in this directory:
- `c31a_ub_v2_cert.json` (`< 1 KB`): exact rational certificate parameters.
- `verify_c31a_ub_v2.py`: self-contained stdlib-only zero-float verifier (self-AST audit, calibrations for `[Tom2026]`, `[Gu2026]`, `[TirC31a2026]`, exact rational verification of Theorem 1, 132-case deterministic Covering Lemma audit on $M_3, M_5, M_{13}$ including real $24 \to 14$ and $23 \to 13$ transitions with 0 rejections, and 8/8 planted-error negative controls strictly rejected).
- `README.md`: complete proof and documentation.

## Upstream Attribution

Builds directly on `[Tom2026]` (Tejasvi Singh Tomar, $M_{13}$ certified upper bound at $z = 223/625, \lambda = 8116075413730513074 / 2^{64}$), `[Gu2026]` (Alex Gu, run-shortening KL-divergence redistribution framework), `[TirC31a2026]` / `[TirC31a2026-v2]`, `[L2009]`, and `[CS1975]`.
