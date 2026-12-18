# Metric TSP Subtour-LP Integrality Gap (`C_75a`) v3 Record

## Certified Upper Bound

$$C_{75a} \le \frac{3}{2} - 5.123017 \cdot 10^{-18}$$

(exact certified rational saving $> \frac{5123017}{10^{24}}$, evaluated to 24 decimal places as `0.000000000000000005123017...` in 100% exact `fractions.Fraction` arithmetic).

### Comparison Against Prior Bounds

| Reference | Saving $\varepsilon$ in $3/2 - \varepsilon$ | Absolute Gain | Relative Gain |
| --- | --- | --- | --- |
| `[Son2026]` (arXiv:2609.34600v1) | $2.78621 \cdot 10^{-18}$ | $+2.33681 \cdot 10^{-18}$ | $+83.871\%$ |
| `[Gu2026]` | $4.900374 \cdot 10^{-18}$ | $+2.22643 \cdot 10^{-19}$ | $+4.543\%$ |
| `[Tir2026-75a]` (live `constants/75a.md`) | $4.907837 \cdot 10^{-18}$ | $+2.15180 \cdot 10^{-19}$ | $+4.384\%$ |
| PR #1079 (`d3lefts`) | $4.9959441 \cdot 10^{-18}$ | $+1.27073 \cdot 10^{-19}$ | $+2.544\%$ |
| PR #1108 (`C_75a_v2`) | $5.068961 \cdot 10^{-18}$ | $+5.4056 \cdot 10^{-20}$ | $+1.066\%$ |
| **This record (`C_75a_v3`)** | **$5.123017 \cdot 10^{-18}$** | - | - |

## Main Theorem and Self-Contained Proof

**Theorem.** Let $n \ge 3$ and let $c$ be any nonnegative symmetric metric on $n$ points. Then
$$\operatorname{TSP}(c) \le \left(\frac{3}{2} - \frac{5123017}{10^{24}}\right) \operatorname{SEP}(c).$$

### 1. Setup and Dual Integration

Following `[Gu2026]` Sections 1-2, split one vertex of an optimal subtour-LP solution into copies $u_0, v_0$ joined by $e_0$ of value $1$ and cost $0$, restrict to $E = \operatorname{supp}(x^0) \setminus \{e_0\}$ with $R = V \setminus \{u_0, v_0\}$ and $L = c \cdot x = \operatorname{SEP}(c)$, and let $T$ be the maximum-entropy spanning tree with marginals $x$. Let $\lambda_T(S) \ge 0$ be an optimal $O$-join dual solution supported on odd cuts $\varnothing \ne S \subseteq R$, so $J(T) = \sum_S \lambda_T(S)$ and $\sum_{S: e \in \delta S} \lambda_T(S) \le c_e$. With $\epsilon_S = x(\delta S) - 2$, $d_T^t(e) = \sum_{S: e \in \delta S,\, \epsilon_S < t} \lambda_T(S)$, and $F(t) = \mathbb{E}\langle x, c - d_T^t \rangle$, integrating $\int_{\epsilon_S}^\infty x(\delta S)(2+t)^{-2}\,dt = 1$ yields the exact identity
$$\frac{L}{2} - \mathbb{E} J(T) = \int_0^\infty \frac{F(t)}{(2+t)^2}\,dt. \tag{1}$$

For each $0 < t \le H = 2015 / 10^{12}$, partition the $t$-near-minimum cuts into $\mathcal{D}$ (crossed on both sides) and $\mathcal{A}$ (crossed on at most one side). By `[Son2026]` Lemma 4.52,
$$Y := \mathbb{E}\sum_{S \in \mathcal{D}} \lambda_T(S) x(\delta S) \le \frac{5t(2+t)}{1-t} L. \tag{2}$$

Suppose for a given $t \in (0, H]$ we construct a deterministic nonnegative edge vector $h: E \to \mathbb{R}_{\ge 0}$ supported on the bottom edges $B$ of the near-min-cut hierarchy $\mathcal{H}$ of $\mathcal{A}$, and a random edge vector $w = w(T)$ satisfying:
$$w \le x, \qquad g := \mathbb{E} w - h \ge 0, \qquad g(\delta S) \ge k(t) x(\delta S) \quad (S \in \mathcal{A},\, S \ne R), \tag{3}$$
$$\mathbb{E}\sum_{S \in \mathcal{A}} \lambda_T(S) w(\delta S) \le \langle c, h \rangle. \tag{4}$$
Pricing $g$ against an independent copy $T'$ gives $\langle c, g \rangle \ge k(t)(L - F(t) - Y)$, while pricing $w(T)$ against $T$ itself gives $\langle c, g \rangle = \mathbb{E}\langle c - d_T^t, w(T) \rangle + \mathbb{E}\langle d_{T, \mathcal{D}}^t, w(T) \rangle + \mathbb{E}\langle d_{T, \mathcal{A}}^t, w(T) \rangle - \langle c, h \rangle \le F(t) + Y$. Combining these two bounds yields
$$F(t) \ge \left(\frac{k(t)}{1 + k(t)} - \frac{5t(2+t)}{1 - t}\right) L. \tag{5}$$

### 2. Parent-Stratified Polygon-Charge Dichotomy (Structural Upgrade)

Build the near-min-cut hierarchy $\mathcal{H}$ for $\mathcal{A}$ (`[KKO2022]` Theorem 6.2, Appendices A-B) with error envelope $d = 7t \le d_0 = 2 \cdot 10^{-8}$ (since $7H = 1.4105 \cdot 10^{-8} < d_0$). All external probabilistic and payment lemmas are invoked verbatim from `[Son2026]` (arXiv:2609.34600v1, Definition 4.2, Lemmas 4.22-4.48, Lemma 4.52) on 7 verbatim rows $\{1, 5, 12, 17, 21, 26, 31\}$.

In `[Gu2026]` and `C_75a_v2`, a uniform Section 6 charge coefficient $C_6 \approx 5.0042$ was subtracted from the worst-case bottom-edge payment gain $a_b = p(s - J_1(d_0))$ on every bottom edge, because a triangle $P = a_1 \cup a_2$ can have $\epsilon_P \le 7t$, giving $\Pr(H_2) \le (\epsilon_S + \epsilon_{S'} + \epsilon_P)/2 \le 5t$. However, the two worst cases (degree-cut parent $J_1$ vs. triangle excess $\epsilon_P > 2t$) **never occur on the same polygon**:

Every polygon $P \in \mathcal{H}$ belongs to exactly one of two classes determined solely by $\mathcal{H}$ (independent of the chosen Song row):

- **Class I (non-triangle polygons, and triangles that are the root $R$ or an original $t$-near-min cut in $\mathcal{A}$):**
  - If $P$ is a non-triangle polygon ($m \ge 4$), then by `[Gu2026]` Section 6 (submodularity on the maximal left/right intervals), $\epsilon_P \le 2t$ and $\epsilon_{S'} \le 2t$ for every boundary interval $S$ with $\epsilon_S < t$. Hence $\Pr(H_i) \le (\epsilon_S + \epsilon_{S'} + \epsilon_P)/2 \le \frac{5}{2} t$, cutting the boundary coefficient in half from $5$ to $5/2$. Including up to $4$ interior intervals per endpoint $i$ gives
    $$C_{6,\mathrm{I}}(t) = \frac{\frac{5}{2}\big(1 + t + \frac{d}{2} + (2+t)\frac{sp}{1-d/2}\big) + 4\big(21d + (2+t)\frac{sp}{1-d/2} \cdot 28\big)}{1 - d} \le 2.50403.$$
  - If $P$ is a triangle that is the root $R$ ($\epsilon_R = 0$) or an original single-cut component in $\mathcal{A}$ ($\epsilon_P < t$), then $P$ has $C_P = \varnothing$, zero interior intervals, $x(L_2) \ge 1 - \epsilon_P/2 > 1 - t/2$, and $\Pr(H_2) \le (t + 2t + t)/2 = 2t$, giving
    $$C_{6,\mathrm{orig\text{-}tri}}(t) = \frac{2\big(1 + t + \frac{d}{2} + (2+t)\frac{sp}{1-d/2}\big)}{1 - t/2} \le C_{6,\mathrm{I}}(t).$$
  - On every Class I bottom edge $e \in B_{\mathrm{I}}$, set $h_e = C_{6,\mathrm{I}}(t) \cdot t x_e$. With baseline payment gain $a_b = p(s - J_1(d_0))$ from `[Son2026]` Lemma 4.47, the net edgewise credit is at least $b_{0,\mathrm{I}} x_e := (a_b - C_{6,\mathrm{I}}(t) t) x_e$. Moreover, for every relevant cut $S$ under a Class I polygon $P$, $\epsilon_P \le 2t$ implies $x(D_S) = \frac{1}{2}(x(\delta S) + x(\delta(P \setminus S)) - x(\delta P)) \ge 1 - t$, so $g(\delta S) \ge b_{0,\mathrm{I}}(1 - t)$.

- **Class II (triangles whose parent in $\mathcal{H}$ is a polygon $\widehat{P}$):**
  - By `KKO21` Fact 4.34 / `KKO22` Fact B.4, any newly inserted hierarchy node with $\epsilon_P \ge t$ that is a triangle (not the union of $\ge 3$ non-root atoms of a non-triangle polygon) must be a non-root atom of a non-triangle polygon $\widehat{P}$, so its direct parent in $\mathcal{H}$ is the polygon $\widehat{P}$.
  - By `[Son2026]` Lemma 4.47, every bottom edge of a polygon $P$ with a polygon parent $\widehat{P}$ has normalized payment increase at most $\max(J_2(d_0), J_3(d_0))$, where
    $$J_2(d_0) = (1 + d_0)(1 + d_0 + 0.31 s) + 2 d_0 s, \qquad J_3(d_0) = (1 + d_0)(d_0 + 0.85 s) + 2 d_0 s,$$
    yielding baseline bottom-edge payment gain $a_{b,\mathrm{poly}} = p(s - \max(J_2(d_0), J_3(d_0))) > 2.0 \cdot 10^{-6}$ (over $40\times$ larger than $a_b$).
  - A Class II triangle has $C_P = \varnothing$, zero interior intervals, $x(L_2) \ge 1 - d/2$, and $\Pr(H_2) \le (t + 2t + 7t)/2 = 5t$, giving
    $$C_{6,\mathrm{II}}(t) = \frac{5\big(1 + t + \frac{d}{2} + (2+t)\frac{sp}{1-d/2}\big)}{1 - d/2} \le 5.00018.$$
  - On every Class II bottom edge $e \in B_{\mathrm{II}}$, set $h_e = C_{6,\mathrm{II}}(t) \cdot t x_e$. The net edgewise credit is at least $b_{0,\mathrm{II}} x_e := (a_{b,\mathrm{poly}} - C_{6,\mathrm{II}}(t) t) x_e \gg b_{0,\mathrm{I}} x_e$, and every relevant cut $S$ under $P$ satisfies $g(\delta S) \ge b_{0,\mathrm{II}}(1 - d/2)$.

Because the edge sets $L_i$ across all polygons $P$ and interior endpoints $i$ are pairwise disjoint subsets of $B = B_{\mathrm{I}} \mathbin{\dot\cup} B_{\mathrm{II}}$, summing over all polygons proves (4) with $\langle c, h \rangle$. Setting $b_0 := \min(b_{0,\mathrm{I}}, b_{0,\mathrm{II}}) = b_{0,\mathrm{I}}$ gives $g_e \ge b_0 x_e$ on every bottom edge $e \in B$, so all degree-node cases (Section 4 exact reservation $f u^* + z_0 \le V_* f$, Section 5 Cases 1-3 with $a_4$ on $n \ge 4$ horizontal bundles) hold with $b_0$, and Case 4 holds with $g_{\mathrm{poly}} = \min(b_{0,\mathrm{I}}(1-t),\, b_{0,\mathrm{II}}(1-d/2))$.

### 3. Multi-Row Convex Mixing and Piecewise-Rational Integration

Because the hierarchy $\mathcal{H}$, the degree-vs-polygon cut partition, and the Class I / Class II bottom-edge partition $B = B_{\mathrm{I}} \mathbin{\dot\cup} B_{\mathrm{II}}$ depend only on $(x, e_0, t)$ and not on the Song row, we form pairwise convex mixtures $w = \lambda_i w_{j_1} + (1 - \lambda_i) w_{j_2}$ and $h = \lambda_i h_{j_1} + (1 - \lambda_i) h_{j_2}$ on each of 200 contiguous subintervals $[t_{i-1}, t_i]$ of $[0, H]$. By linearity of expectation and edgewise convexity, (3) and (4) hold on $[t_{i-1}, t_i]$ with
$$k_i = \frac{\min\!\big(\lambda_i g_{\mathrm{deg},j_1} + (1-\lambda_i) g_{\mathrm{deg},j_2},\; \lambda_i g_{\mathrm{poly},j_1} + (1-\lambda_i) g_{\mathrm{poly},j_2}\big)}{2 + t_i}.$$
With $A_i = k_i / (1 + k_i)$ and $B_i = 5(2 + t_i)/(1 - t_i)$ satisfying $A_i - B_i t_i > 0$, exact integration over $[t_{i-1}, t_i]$ gives
$$\int_{t_{i-1}}^{t_i} \frac{F(t)}{(2+t)^2}\,dt \ge L \cdot \frac{A_i(t_i - t_{i-1}) - \frac{B_i}{2}(t_i^2 - t_{i-1}^2)}{(2 + t_i)^2}.$$
Summing over $i = 1, \dots, 200$ yields $\frac{L}{2} - \mathbb{E} J(T) > \frac{5123017}{10^{24}} L$.

## Verification and Replay

Files in `/Users/ntiruviluamala/math-wave/records/C_75a_v3/`:
- `verify_c75a_v3.py` (SHA-256: `1410c5df6461548b1b96f85f1bd3f89bda0b14511af549c9a852ec1529fd5127`): standalone pure-stdlib, zero-float, zero-assert `fractions.Fraction` verifier.
- `schedule_witness.json` (SHA-256: `e3933d9492b67658cb3dfc3f45eb293ba68309fedc4bd7685d4128043375e874`): exact rational witness (7 verbatim rows from `[Son2026]` Definition 4.2 and 200 contiguous subinterval mixing tuples).

Replay command:
```bash
python3 -W error verify_c75a_v3.py
```

Verified receipt summary:
- Exit code `0`, `0` warnings, `0` AST float literals/calls, `0` `assert` statements, `0` floating-point library imports.
- Runtime: `~0.33s` (`332 ms` on arm64 Darwin, Python 3.12.13).
- Certified saving: `0.000000000000000005123017...` (`> 5123017 / 10^24`).
- Charge coefficients: `C6_I_max = 2.504029536252`, `C6_II_max = 5.000175988611`.
- Negative controls: `8/8` strictly refused (`NC1` overtight target, `NC2` hierarchy cap violated, `NC3` integrand negative, `NC4` reservation demand exceeded, `NC5` $n \ge 5$ / $n = 4$ supply exceeded, `NC6` invalid mixing weight, `NC7` partition gap, `NC8` Class II polygon-parent credit ordering broken).
