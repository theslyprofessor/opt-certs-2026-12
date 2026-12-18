# Certified Upper Bound `C_31b < 0.677442958670554` (Four-Letter Chvatal-Sankoff Constant)

Exact zero-float rational certificate establishing:
$$C_{31b} = \gamma_4 \le \frac{2\log(4z) + 3 \cdot 4^{-13}\Delta}{\log\lambda} < \frac{677442958670554}{10^{15}} = 0.677442958670554^*.$$

## Summary

- **Live record (`[Tir2026-31b-v2]`):** `0.677442958690899*` (zero-gap-modification run shortening at `k = 15`, `j_max = 0`, gain `6.1003 * 10^-12` over `[NW2026-31b]`).
- **Base automaton record (`[NW2026-31b]`):** `0.677442958697*` (`2*log(4z)/log(lambda)` in `[0.6774429586969989, 0.6774429586969990]` on `[Son2026h]`'s `S**^{red}_{7,7}` automaton at `z = 1617/10000`, `lambda = 2762742772/10^10`).
- **Open PRs on `31b` UB:** None (checked `teorth/optimizationproblems` open PRs on 2026-12-18).
- **New certified upper bound:** `0.677442958670554*` (exact rational enclosure `[0.6774429586705533, 0.6774429586705534]`).
- **Strict improvement over live `[Tir2026-31b-v2]`:** `>= 2.03456 * 10^-11` (`4.335x` the gain of `[Tir2026-31b-v2]` over `[NW2026-31b]`, total gain `>= 2.64455 * 10^-11` over `[NW2026-31b]`).

## 1. Main Theorem

Let $\Sigma = \{0, 1, 2, 3\}$, let $X_n, Y_n \in \Sigma^n$ be independent uniformly random strings, and let $L_n = \mathrm{LCS}(X_n, Y_n)$ and $C_{31b} = \gamma_4 := \lim_{n \to \infty} \mathbb{E}[L_n]/n$. All logarithms are natural.

**Theorem 1.** Let $h = 7$, $b = 2h - 1 = 13$, $k = b = 13$, $j_{\mathrm{full}} = 5$, $\beta = 14/25$, and take the certified parameters of `[NW2026-31b]` on `[Son2026h]`'s prefix-padded bisimulation-reduced automaton $S^{**,\mathrm{red}}_{7,7}$ ($N = 626{,}120{,}518$ canonical $S_4$-orbits):
$$z = \frac{1617}{10000}, \qquad \lambda = \frac{2762742772}{10^{10}}, \qquad r = \frac{z^2}{\lambda(1 - 3z)}, \qquad q = \frac{z}{r},$$
$$\kappa = \frac{1 - 3z^2}{1 - 3z}, \qquad v_* = \frac{q}{\kappa}, \qquad S_5 = \sum_{j=1}^{5} v_*^j, \qquad \theta = q - (1 - q) S_5,$$
$$H = \frac{1}{1 - r} - \frac{\theta}{1 - z}, \qquad M_{\mathrm{tot}} = \frac{H}{1 - q} + \beta v_*^6, \qquad M_0 = \frac{1 - \theta}{1 - q} + \beta v_*^6.$$
Then
$$C_{31b} \le \frac{2\log(4z) + 3 \cdot 4^{-13}\Delta}{\log \lambda} < \frac{677442958670554}{10^{15}} = 0.677442958670554,$$
where
$$\Delta = \frac{3}{4}\log\left(\frac{3 M_{\mathrm{tot}}}{4 M_0}\right) + \frac{1}{4}\log\left(\frac{3(1 - q) M_{\mathrm{tot}}}{4}\right) - \frac{1}{3}\log(4r) + \sum_{d=1}^{\infty} \frac{3(\theta q)^d}{4 d (4 - q^d)} \in [0.0007609827074964,\; 0.0007609827111596].$$

## 2. Four-Letter `lcsuf` Gap-Shortened Covering Lemma on $S^{**}_{h,h}$

From `[Kir2026]`, `[Son2026h]`, and `[NW2026-31b]`, the lifted witness $v$ on $S^{**}_{7,7}$ yields a constant $C = v_{q_0^*} / v_{\min} < \infty$ such that
$$\sum_{\pi\text{ accepted},\; |\pi| \le 2n} w(\pi) \le (2n + 1) C, \qquad w(\pi) = z^{|X_\pi| + |Y_\pi|} \lambda^{-m(\pi)}.$$
Every canonical UP-first backtracking path $\pi$ of $(0^h X, 0^h Y)$ decomposes into $m(\pi)$ segments $(\mathrm{RIGHT}(v'_r), \mathrm{DOWN}(u'_r), \mathrm{DIAG}(c_r))$ with $c_r \notin \mathrm{chars}(u'_r) \cup \mathrm{chars}(v'_r)$. In any maximal $c$-run of $X_\pi$ of length $\ell = p + s$, all $p$ `DIAG(c)` matches precede all $s$ `DOWN(c)` skips, and for $2 \le i \le p$ the $i$-th match segment has empty DOWN phase ($u'_i = \varepsilon$) and gap $v'_i \in (\Sigma \setminus \{c\})^*$.

For two strings $a, b \in (\Sigma \setminus \{c\})^*$, let $\mathrm{lcsuf}(a, b)$ denote their longest common suffix.

**Lemma 2 (Four-Letter `lcsuf` Covering Lemma for $S^{**}_{h,h}$).** The following two shortenings can be applied simultaneously to the runs of any true canonical path $\pi$ of $(0^h X, 0^h Y)$, and the resulting path $\pi'$ is accepted by $S^{**}_{h,h}$ from $q_0^*$:
1. **Operation 1 (Skip shortening):** Reduce $s$ to any $s' \in \{0, 1, \dots, s\}$ by deleting $s - s'$ of the $s$ consecutive `DOWN(c)` steps.
2. **Operation 2 (Match and `lcsuf` gap shortening):** If $p \ge b = 2h - 1$, reduce $p$ to any $p' \in \{h, h + 1, \dots, p - 1\}$. Let $w = p - p' \ge 1$. Replace the gap $v'_i$ of the $i$-th match segment of the run by
   $$u_i = \mathrm{lcsuf}(v'_i, v'_{i + w}) \qquad (p' - h + 2 \le i \le h),$$
   and delete match segments $h + 1, \dots, h + w$ of the run. (If $p' \ge b$, the gap-modification range is empty and no gap is modified.)

*Proof.* We maintain the standard $S^{**}_{h,h}$ boundary invariant from `[Tir2026-31b]`: at each true cell $(I, J)$ with $e$ deleted matches, $L_{\mathrm{mach}} + e = F(I, J)$, strictly increasing row labels $\phi(0) < \dots < \phi(h) \le I$ and column labels $\psi(0) < \dots < \psi(h) = J$ matching $x_1 \dots x_h$ and $y_1 \dots y_h$, and $W_{\mathrm{col}}[r] + e \le F(\phi(r), J)$, $W_{\mathrm{row}}[s] + e \le F(I, \psi(s))$.

- **Skipping `RIGHT` prefixes during segments $p' - h + 2 \le i \le h$:** Replacing $v'_i$ by its suffix $u_i$ simply skips a prefix of `RIGHT` steps inside segment $i$ (note $i \ge 2$, so $u'_i = \varepsilon$). Along any `RIGHT` phase, $F$ is constant and $\phi(h - 1) < \phi(h) = I$ is untouched. By monotonicity of $F$, skipping `RIGHT` steps preserves both edge inequalities, preserves $\mathrm{col}_d[h] = 0$ and $\mathrm{col}_d[h - 1] < 0$ for every retained `RIGHT(d)` step, shrinks $V_{\mathrm{forb}}$, keeps $U_{\mathrm{forb}} = \emptyset$, and keeps $c \notin V'' \cup U'' \cup C_{\mathrm{forb}}$. Hence every segment $1, \dots, h$ is accepted.
- **Deletion and divider phase:** After the $h$-th `DIAG(c)` match at true corner $(i, j)$, $x_1 = \dots = x_h = c$ and $V = U = \emptyset$. Deleting match segments $h + 1, \dots, h + w$ (ending at $(i + w, j')$) and relabelling $\phi'(a) = i + w - h + a$ ($0 \le a \le h$) adds $w$ matched $c$'s on both sides and restores $W_{\mathrm{col}}[a] + e + w \le F(\phi'(a), j')$. During the $p' - h \ge 0$ retained match segments $h + w + 1, \dots, p$, the divider argument across $(i + t, j) \to (i + w + t, j')$ is identical to `[Tir2026-31b]`: every `RIGHT` step depends only on $\phi'$, and $c \notin R_{\mathrm{forb}} \cup C_{\mathrm{forb}}$ keeps `DIAG(c)` accepted at every step.
- **End-of-run relabelling ($t = p' - h$):** If at least $h$ new columns were added during the retained segments, $k_{\mathrm{div}} \le 0$ and the invariant already holds with offset $e + w$. Otherwise, some old columns $1, \dots, k_{\mathrm{div}}$ remain among the last $h$ letters of $y$:
  - Every remaining old match letter $c$ has original order $a \in \{p' - h + 1, \dots, h\} \subseteq \{1, \dots, h\}$ (since $p' \ge h$), and is relabelled to the $(a + w)$-th match letter $c$ of $\tilde{Y}$; the interval $(\psi_{\mathrm{old}}, \psi_{\mathrm{new}}]$ contains the $w$ matched $c$'s numbered $a + 1, \dots, a + w$.
  - Every remaining old gap letter $d \neq c$ precedes some match $a$ with $p' - a + 2 \le h$, hence $p' - h + 2 \le a \le h$. Because $v'_a$ was replaced by $u_a = \mathrm{lcsuf}(v'_a, v'_{a + w})$, the remaining gap letters before match $a$ form a suffix of $u_a$ and therefore match the suffix of $v'_{a + w}$ immediately preceding the $(a + w)$-th match of $\tilde{Y}$. Relabelling them to that suffix places the $w$ matched $c$'s numbered $a, \dots, a + w - 1$ inside $(\psi_{\mathrm{old}}, \psi_{\mathrm{new}}]$.
  - Column $0$ is relabelled to $\psi_{\mathrm{new}}(1) - 1$; its interval also contains $w$ matched $c$'s numbered $a, \dots, a + w - 1$ (where $a$ is the match associated with column $1$).
  - Thus $W_{\mathrm{row}}[s] + e + w \le F(i + w + t, \psi_{\mathrm{new}}(s))$ holds for all $0 \le s \le h$, with matching letters and strictly increasing labels. Operation 1 then applies cleanly to the subsequent `DOWN(c)` steps. $\square$

## 3. Exact Preimage Weight Bound

Set $d = p - b$, $d' = p' - b$, $A_d = r^d$ ($d \ge 0$), $A_{-j} = (r\kappa)^{-j}$ ($1 \le j \le h - 1 = 6$), and $\mu(d, s) = A_d z^s$.
For $p \ge b$ and $p' = b - j < b$ ($1 \le j \le 6$, $w = p - p' \ge j$):
- The $j$ modified index pairs $(i, i + w)$ ($p' - h + 2 \le i \le h$) satisfy $h < p - h + 2 \le i + w \le h + w$, so all $j$ pairs are strictly disjoint and every $i + w$ lies inside the deleted region $\{h + 1, \dots, h + w\}$.
- The $w - j$ unpaired deleted match segments sum to $r^{w - j}$.
- For each paired index $i$ with fixed output gap $u_i \in (\Sigma \setminus \{c\})^*$, every preimage pair $(v'_i, v'_{i + w})$ with $\mathrm{lcsuf}(v'_i, v'_{i + w}) = u_i$ writes uniquely as $v'_i = x \cdot u_i$, $v'_{i + w} = y \cdot u_i$ where $x, y \in (\Sigma \setminus \{c\})^*$ do not share the same final letter. With $S = \sum_{x \in (\Sigma \setminus \{c\})^*} z^{|x|} = 1/(1 - 3z)$, summing $z^{|x| + |y|}$ over all valid $(x, y)$ gives $S^2 - 3 z^2 S^2 = (1 - 3z^2)/(1 - 3z)^2$. Including the `DIAG(c)` factor $z^2/\lambda$ and the $u_i$ factor $z^{|u_i|} \le 1$, each paired gap contributes at most
  $$\frac{z^2}{\lambda} \cdot z^{|u_i|} \cdot \frac{1 - 3z^2}{(1 - 3z)^2} = r \cdot z^{|u_i|} \cdot \frac{1 - 3z^2}{1 - 3z} \le r \kappa.$$
- Combining with $z^{s - s'}$ from Operation 1 gives $\sum_{\text{preimages }\pi} w(\pi) \le w(\pi') \mu(d, s) / \mu(d', s')$.

## 4. Max-Flow Redistribution and Single-Point Split on $d = -6$

Take $k = b = 13$ ($t = \ell - 13 = d + s \ge 0$), $j_{\mathrm{full}} = 5$, and $\beta = 14/25$ on $d = -6$ ($p' = 7 = h$):
- Share $1 - \beta = 11/25$ of column $d = -6$ ($s \ge 6$, $t \ge 0$) is handled by Operation 1 alone (valid because $Z(0) < 0$ and $f_0, f_1 < 0 < f_2 < \dots$).
- Share $\beta = 14/25$ of the tail $(d = -6, s \ge 7)$ ($t \ge 1$) is handled by Operation 1 alone (valid because $Z(1) < 0$ and $f_1 < 0 < f_2 < \dots$).
- Share $\beta = 14/25$ of the single point $(d = -6, s = 6)$ ($t = 0$) enters the max-flow domain $\mathcal{D} = \{(d, s) : d \ge -5, s \ge 0, d + s \ge 0\} \cup \{(-6, 6)\}$ with weight $\beta \mu(-6, 6) = \beta v_*^6$.
- All columns $p < 7$ are handled by Operation 1 alone (valid because $Z(0) < 0$).

Setting $P_t = 3 \cdot 4^{-(t+1)}$, $Q_t = M_t / M_{\mathrm{tot}}$, $g_t = P_t / Q_t$, and $f_t = g_t - 1$:
- $\sum_{\mathcal{D}} \mu f_t = 0$ identically.
- Exact rational arithmetic certifies $f_0 < 0$, $f_1 < 0$, $f_2 > 0$, $g_2 / g_1 > 1$ (hence $f_t > 0$ for all $t \ge 2$), $Z(0) < 0$, $Z(1) < 0$, $Z(2) > 0$, and prefix-extension growth $g_t / g_{t - 1} < 1/(4r) < 1/(4z)$ for all $t \ge 1$.
- By Hall's theorem and the upper-set reduction of `[Gu2026]` (Section 4), $\sum_{\mathcal{U}} \mu f_t \ge 0$ holds for every upper set $\mathcal{U} \subseteq \mathcal{D}$ once
  $$B(m) + \sum_{j=1}^{5} v_*^j z^{-\min(j, m)} \min\{0, Z(\max(m - j, 0))\} + \mathbf{1}_{m \le 6}\,\beta v_*^6 z^{-m} f_0 \ge 0 \qquad (m \ge 1).$$
  For $m = 0$ the upper-set bound holds directly from $\sum_{\mathcal{D}} \mu f_t = 0$, $Z(0) < 0$, and $f_0 < 0$. For $m \ge 7$, $m - j \ge 2$ for all $j \le 5$ and $(-6, 6)$ is excluded, so the LHS equals $B(m) > 0$. For $m = 1, \dots, 6$, exact rational tail bounds certify every margin strictly positive (minimum margin $\ge 0.00737176$ at $m = 6$).
- Applying Jensen's inequality and summing interior run probabilities $9 \cdot 4^{-\ell - 1}$ over $\ell \ge 13$ gives $\lim_{n \to \infty} \mathbb{E}[\log G(X)]/n = 3 \cdot 4^{-13} \Delta$ and Theorem 1. $\square$

## 5. Verification

Run the standalone pure-Python 3 stdlib zero-float verifier (`~1.05s`, zero warnings, zero external dependencies):

```bash
python3 -W error verify_c31b_ub_v2.py
```

Files in this directory:
- `c31b_ub_v2_cert.json` (`< 1 KB`): exact rational certificate parameters.
- `verify_c31b_ub_v2.py`: self-contained stdlib-only zero-float verifier (self-AST audit, calibrations for `[Son2026h]`, `[NW2026-31b]`, `[Tir2026-31b-v2]`, exact rational verification of Theorem 1, 536-test deterministic Covering Lemma audit on $S^{**}_{3,3}$ and $S^{**}_{7,7}$ with 0 rejections, and 8/8 planted-error negative controls strictly rejected).
- `README.md`: complete proof and documentation.

## Upstream Attribution

Builds directly on `[NW2026-31b]` (Devin Wright / NIGHTFALL, `S**^{red}_{7,7}` positive integer witness at `z = 1617/10000`, `lambda = 2762742772/10^10`), `[Son2026h]` (`S**^{red}_{7,7}` bisimulation reduction), `[Kir2026]` (`S**_{hx,hy}` single-step mask-closed automaton), `[Gu2026]` (run-shortening KL redistribution and max-flow lower-set framework), `[Tir2026-31b]` / `[Tir2026-31b-v2]` (four-letter $S^{**}_{7,7}$ covering framework), `[L2009]`, and `[CS1975]`.
