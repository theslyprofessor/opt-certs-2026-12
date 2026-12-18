# Lower Bound $C_{30a} \ge 21489/2000 = 10.7445$ for $\mathrm{Av}(1324)$

## Main Result

Let $S_n(1324) = |\mathrm{Av}_n(1324)|$ and $C_{30a} := \lim_{n \to \infty} S_n(1324)^{1/n}$. We prove

$$C_{30a} \;\ge\; \frac{21489}{2000} \;=\; 10.7445.$$

This improves the previous best lower bound $21451/2000 = 10.7255$ of Kawane (`Kaw2026-30a`) by $+38/2000 = +0.0190$, and improves Gu (`Gu2026`, $32/3 = 10.666667$) by $+0.077833$.

## New Mathematical Ingredient: The Right-Spine Transfer Lemma

We work in the descending $\mathrm{Av}(213)/\mathrm{Av}(132)$ plane-forest staircase framework of [BBEPP2017] and [Gu2026]. For plane forests $U, S$, let $f(U, S)$ be the number of admissible domino interleavings of the preorder of $U$ (blue) and the postorder of $S$ (red). For $0 < t < 1/4$, let $\kappa(t) = (1 - \sqrt{1 - 4t})/2 \in (0, 1/2)$ be the tree generating function (so $t = \kappa(t)(1 - \kappa(t))$), and let $\Phi(t) = 1/(1 - \kappa(t))$ be the plane-forest generating function.

In [Gu2026], Lemma 10.2 proves that if $G(U^+) \ge \mu G(U)$ for every leaf addition $U \to U^+$, then $(\mathcal{T} G)(S) := \sum_U z^{|U|} f(U, S) G(U)$ satisfies $(\mathcal{T} G)(S^+) \ge \Phi(z\mu) (\mathcal{T} G)(S)$. Both [Gu2026] and [Kaw2026-30a] apply this twice to obtain a leaf-addition factor $\theta < \Phi(z \Phi(z))$ for the two-step bridge $\mathcal{H}(S_1, S_2) = \sum_{T,U} z^{|T|+|U|} f(S_1, T) f(T, U) f(U, S_2)$.

We replace Lemma 10.2 with a sharp bound that exploits multi-forest attachment along the right spine of $U$ immediately preceding the insertion place.

**Theorem (Right-Spine Transfer Lemma).** Let $z, \mu > 0$ with $t := z\mu < 1/4$, let $q := \kappa(t) \in (0, 1/2)$, and define
$$\Psi(t) \;:=\; \frac{1 - q}{1 - 2q}.$$
Let $G$ be a function from plane forests to $[0, \infty)$ such that $G(U^+) \ge \mu G(U)$ whenever $U^+$ is obtained from $U$ by adding a leaf. Then for every plane forest $S$ and every $S^+$ obtained from $S$ by adding a leaf,
$$(\mathcal{T} G)(S^+) \;\ge\; \Psi(z\mu)\, (\mathcal{T} G)(S).$$

Moreover, for $\mu > 1$, $\Psi(t) > \mu$ holds if and only if
$$t \;>\; \frac{\mu(\mu - 1)}{(2\mu - 1)^2}.$$

### Proof

If $(\mathcal{T} G)(S) = \infty$, the bound is immediate from $f(U, S^+) \ge f(U, S)$. Assume $W_{\mathrm{all}} := (\mathcal{T} G)(S) < \infty$.

Let $\ell$ be the new leaf of $S^+$, and let $d$ be the vertex of $S$ following $\ell$ in the postorder of $S^+$ (if any). Let $\mathcal{X}$ be the set of all admissible pairs $(U, \varepsilon)$ for $S$. For each $(U, \varepsilon) \in \mathcal{X}$, define the *insertion place* in $\varepsilon$ to be immediately before $d$ (or at the end of $\varepsilon$ if $d$ does not exist). Let $e$ be the first blue vertex after the insertion place (if any), and let $w_0 := p_e$ be the parent of $e$ in $U$ (or the virtual super-root $\top$ if $e$ is a root or does not exist).

Define the *right-spine length* $s(U, \varepsilon) \in \mathbb{Z}_{\ge 0}$ as follows:
- If the letter immediately before the insertion place does not exist or is red, set $s(U, \varepsilon) := 0$.
- If the letter immediately before the insertion place is a blue vertex $v_0$, then $v_0$ immediately precedes $e$ in the preorder of $U$ (or is the last vertex of $U$ in preorder). Hence $v_0$ is a descendant of $w_0$ (possibly $v_0 = w_0$ when $e$ is the first child of $v_0$). Set $s(U, \varepsilon) := \mathrm{depth}(v_0) - \mathrm{depth}(w_0) \ge 0$, and let $w_1, \dots, w_s$ ($w_s = v_0$) be the vertices strictly below $w_0$ on the path from $w_0$ down to $v_0$. Because $v_0$ immediately precedes $e$ in preorder, $w_s$ is a leaf of $U$ and $w_{i+1}$ is the last child of $w_i$ for each $1 \le i < s$.

For $k \ge 0$, let $W_{=k} := \sum_{s(U,\varepsilon)=k} z^{|U|} G(U)$ and $W_{\ge k} := \sum_{s(U,\varepsilon) \ge k} z^{|U|} G(U)$, so $W_{\ge 0} = W_{\mathrm{all}}$ and $W_{=k} = W_{\ge k} - W_{\ge k+1}$.

**Step 1 (Spine recurrence $W_{=k} \ge t W_{\ge k-1}$ for all $k \ge 1$).** Fix $k \ge 1$ and $(U, \varepsilon) \in \mathcal{X}$ with $s(U, \varepsilon) \ge k - 1$. Insert a new blue leaf $v_{\mathrm{new}}$ into $U$ as the last child of $w_{k-1}$ (if $k \ge 2$) or as a sibling of $e$ immediately before $e$ (if $k = 1$), and insert $\mathbf{b}(v_{\mathrm{new}})$ at the insertion place of $\varepsilon$, producing $(U_1, \varepsilon_1)$.
- *Preorder:* $v_{\mathrm{new}}$ falls immediately after $w_s$ (when $s \ge 1$) and immediately before $e$, so $\varepsilon_1$ respects the preorder of $U_1$.
- *Admissibility:* In any forbidden quadruple $(x, y, x', y')$ in $\varepsilon_1$, $y \ne v_{\mathrm{new}}$ since $v_{\mathrm{new}}$ is a leaf. If $y' = v_{\mathrm{new}}$ and $k = 1$, then $y$ is an ancestor of $e$ and replacing $y'$ by $e$ gives a forbidden quadruple in $\varepsilon$. If $y' = v_{\mathrm{new}}$ and $k \ge 2$, then $y$ is $w_s$ or a proper ancestor of $w_s$; since no red letter lies between $w_s$ and $v_{\mathrm{new}}$, we must have $y \ne w_s$ and $x'$ lies between $y$ and $w_s$, so replacing $y'$ by $w_s$ gives a forbidden quadruple in $\varepsilon$.
- *Spine length and injectivity:* The right spine of $(U_1, \varepsilon_1)$ is $w_1, \dots, w_{k-1}, v_{\mathrm{new}}$, so $s(U_1, \varepsilon_1) = k$. Deleting the blue leaf immediately before the insertion place recovers $(U, \varepsilon)$ uniquely.
- *Weight:* $z^{|U_1|} G(U_1) \ge (z\mu) z^{|U|} G(U) = t z^{|U|} G(U)$. Summing over $(U, \varepsilon)$ gives $W_{=k} \ge t W_{\ge k-1}$.

**Step 2 (Geometric lower bound $W_{\ge k} \ge q^k W_{\mathrm{all}}$).** Put $c_k := W_{\ge k} / q^k \ge 0$. Since $t = q(1-q)$, the recurrence $W_{\ge k} - W_{\ge k+1} \ge t W_{\ge k-1}$ rewrites as $(1 - q)(c_k - c_{k-1}) \ge q(c_{k+1} - c_k)$, i.e., $\Delta_{k+1} \le \frac{1-q}{q} \Delta_k$ where $\Delta_k := c_k - c_{k-1}$. Since $\frac{1-q}{q} > 1$ (as $q < 1/2$), if $\Delta_m < 0$ for some $m \ge 1$ then $\Delta_{m+j} \le (\frac{1-q}{q})^j \Delta_m < 0$ for all $j \ge 0$, forcing $c_{m+N} \to -\infty$, contradicting $c_{m+N} \ge 0$. Hence $c_k \ge c_0 = W_{\mathrm{all}}$ for all $k \ge 0$.

**Step 3 (Multi-forest spine attachment).** For each $(U, \varepsilon) \in \mathcal{X}$ with $s = s(U, \varepsilon)$ and every $(s+1)$-tuple of plane forests $(A_0, A_1, \dots, A_s)$, attach $A_s$ as children of $w_s$, $A_i$ as last children of $w_i$ ($1 \le i < s$), and $A_0$ as siblings of $e$ immediately before $e$, and insert $\mathbf{r}(\ell)\mathbf{b}(A_s)\mathbf{b}(A_{s-1})\cdots\mathbf{b}(A_0)$ at the insertion place of $\varepsilon$.
- *Preorder, admissibility, and injectivity:* The preorder matches $(A_s, \dots, A_0)$ in order immediately before $e$. In any forbidden quadruple $(x, y, x', y')$, $x' \ne \ell$ ($\ell$ is a leaf); if $x = \ell$ replace $x$ by $d$; $y \notin \bigcup A_i$ since no red letter lies inside any $A_i$; if $y' \in A_0$ replace $y'$ by $e$; if $y' \in A_i$ ($i \ge 1$) then $y$ is a proper ancestor of $w_s$ and $x'$ precedes $w_s$, so replace $y'$ by $w_s$. Given $(U', \varepsilon')$, the blue letters between $\ell$ and $d$ form complete subtrees whose parents in $\{w_0, \dots, w_s\}$ uniquely recover $(U, \varepsilon, A_0, \dots, A_s)$.
- *Weight:* Summing over all $(A_0, \dots, A_s)$ contributes $\Phi(t)^{s+1} z^{|U|} G(U)$.

Summing over all $(U, \varepsilon) \in \mathcal{X}$ and applying Step 2 (noting $q \Phi(t) = q/(1-q) < 1$):
$$(\mathcal{T} G)(S^+) \;\ge\; \Phi(t) W_{\mathrm{all}} + \sum_{k=1}^{\infty} \bigl(\Phi(t)^{k+1} - \Phi(t)^k\bigr) W_{\ge k} \;\ge\; W_{\mathrm{all}} \Bigl(\frac{1}{1-q} + \frac{q}{1-q} \sum_{k=1}^{\infty} \Bigl(\frac{q}{1-q}\Bigr)^k\Bigr) \;=\; \frac{1-q}{1-2q}\, W_{\mathrm{all}}.$$

Finally, solving $\mu = (1-q)/(1-2q)$ gives $q = (\mu - 1)/(2\mu - 1) \in (0, 1/2)$ for $\mu > 1$, so $\Psi(t) > \mu \iff t > q(1-q) = \mu(\mu-1)/(2\mu-1)^2$. $\square$

The bound is sharp: equality holds for $G \equiv 1$ and $S = \varnothing \to [\varnothing]$.

## Certified Parameters and Proof Architecture

Applying the Right-Spine Transfer Lemma twice to $\mathcal{H}(S_1, S_2) = (\mathcal{T}^2 G_0)(S_2)$ yields exact rational parameters:
- $C_{\mathrm{LB}} = 21489/2000 = 10.7445$, $z = 2000/21489$
- $\mu_1 = 226217/200000 = 1.131085 < \Psi(z)$
- $q = 7673/62500 = 0.122768$, $t_0 = q(1-q)$, $\theta = t_0/z = 1.15713986\ldots < \Psi(z\mu_1)$
- $v = 2617937/1000000 = 2.617937$, certifying $z\theta^2 < v^{-2}(1 - v^{-2})$ and $v^{-2} < 1/2$

By [Gu2026], Proposition 11.4, assuming $C_{30a} < C_{\mathrm{LB}}$ implies $\mathcal{Z}_v = \sum_{T,U} z^{|T|+|U|} f(T,U) M_v(\bar T) M_v(U) < \infty$. Following the exact rational moment-LP, geometric tail contraction, and multi-exponential log-series contradiction framework of [Kaw2026-30a]:
1. **Exact base ($|L| \le 6$):** All $1 + 1 + 2 + 5 + 14 + 42 + 132 = 197$ plane forests are evaluated in exact `Fraction` arithmetic at $K = 6$ points $s_0 = r = 1/(1-q)$ and $(63/50, 36/25, 33/20, 37/20, 2)$.
2. **Moment-LP recursion ($6 \le m \le 134$):** $774$ exact rational certificates (`DEN_Y = 10^9`, `DEN_W = 10^8`, finite cutoff $J_0 = 80$, exact infinite-$j$ monotone-ratio tail domination) certify upper bounds $Y[m][k] \ge \max_{|L|=m} y_k(W_L)$.
3. **Geometric tail closure ($m \ge 135$):** $\rho_* = 0.95534713\ldots < 1$ and $K_t = 2509/10000$ close all $m \ge 135$ unconditionally.
4. **Six-exponential contradiction:** At $p \in \{221/1000, 303/1000, 307/1000, 79/200, 399/1000, 229/500\}$, exact rational quadratic root brackets (with global discriminant identity $\mathrm{Disc}(P_{s_0}) = (1-2s_0)^3(9-2s_0)/(16 s_0^2) > 0$) and odd-power rational log-series bounds certify:
   $$\alpha_{\mathrm{lo}} = 0.1443244600\ldots \;>\; 0.1443116160\ldots = \sum_{j=1}^6 A_j \bar\mu_j, \qquad \text{margin} = +0.0000128440 > 0.$$

## Verification

Run the standalone pure-Python standard-library verifier (zero floats, zero `assert` statements):

```bash
python3 -W error verify_c30a_lb_v2.py
```

The verifier performs:
- AST self-audit (`float_literals == 0`, `float_calls == 0`, `assert_nodes == 0`).
- Exact rational sanity check of the Right-Spine Transfer Lemma over all $126$ forest leaf-addition pairs for $|S| \le 4$ (witnessing exact sharpness).
- Full exact `Fraction` verification of `cert_c30a_lb_v2.json` (`39,573` bytes, SHA-256 `b945ac4113dc94a750620d9ec5827c6364422da99ff839a6af8861b5427dc729`).
- `8/8` planted-error negative controls covering every stage of the proof.

## References

- **[BBEPP2017]** D. Bevan, R. Brignall, A. Elvey Price, J. Pantone, *A structural characterisation of Av(1324) and new bounds on its growth rate*, European J. Combin. 88 (2020), 103115 (arXiv:1711.10325).
- **[Gu2026]** Q. (Alex) Gu, *The growth rate of 1324-avoiding permutations is between 32/3 and 12.994*, Zenodo preprint, doi:10.5281/zenodo.25218745 (2026).
- **[Kaw2026-30a]** R. R. Kawane, *Double-Sided Exact Rational Bounds for the Stanley-Wilf Limit of 1324-Avoiding Permutations ($21451/2000 \le C_{30a} < 64657/5000$)*, Zenodo preprint, doi:10.5281/zenodo.25244580 (2026).
