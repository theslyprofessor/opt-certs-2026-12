# Certified Lower Bound Improvement on $C_{31a}$ (Binary Chvatal-Sankoff Constant)

## Headline Result

$$C_{31a} \ge \frac{429{,}603{,}489}{2^{29}} + \frac{1}{2^{98} - 1} = \frac{136{,}146{,}780{,}172{,}747{,}886{,}793{,}841{,}379{,}756{,}860{,}556{,}639}{170{,}141{,}183{,}460{,}469{,}231{,}731{,}687{,}303{,}715{,}347{,}234{,}816}$$

Floor-truncated 40-digit decimal:
- **This record:** `0.8001988548785448074340820312531554436208...`
- **[Fra2026] (`w24.ecert`):** `0.80019885487854480743408203125` (exact terminating decimal, $859{,}206{,}978 / 2^{30} = 429{,}603{,}489 / 2^{29}$)
- **Strict improvement:** $+\delta = \frac{1}{2^{98} - 1} = \frac{1}{316{,}912{,}650{,}057{,}057{,}350{,}374{,}175{,}801{,}343} > 3.1554436 \times 10^{-30} > 0$.

This strictly improves the live lower bound `[Fra2026]` on `C_31a` (`teorth/optimizationproblems`) by an exact, zero-float local-surgery epoch theorem layered cleanly on top of `[Fra2026]`'s $W=24$ ($w=12$) Klein-4 symmetric balanced corner automaton certificate `w24.ecert` (SHA-256 `16e42a929577f3078f8e44824e9aaaad0176c185af7641e28af975b0d784d4b2`).

## Mathematical Proof Summary

Let $w = 12$ ($W = 24$). By `[Fra2026]` (`Eager.lean` Lemma 4.4 and `corner_checker.cpp`), `w24.ecert` lifts to a single-step `CornerCert` with ratio $\lambda_0 = 2R/S = 859{,}206{,}978 / 2^{30}$, Klein-4 invariant state set $\widetilde{\mathrm{mem}}$ containing all zero-arm start states $(x, y, 0^w, 0^w)$, and bounded Klein-4 invariant potential $\tilde{u} \in [0, \tilde{K}]$ such that:
- For any state $s = (x, y, dv, dh) \in \widetilde{\mathrm{mem}}$, `CornerStep` holds for forced `RIGHT` if $\mathrm{cnt}(dv) < \mathrm{cnt}(dh)$, forced `DOWN` if $\mathrm{cnt}(dh) < \mathrm{cnt}(dv)$, and at least one of `DOWN` or `RIGHT` if $\mathrm{cnt}(dv) = \mathrm{cnt}(dh)$.
- Thus $Z_t = (cv_t + ch_t) - \lambda_0 t + \frac{2}{\tilde{S}} \tilde{u}(s_t)$ is a submartingale ($\mathbb{E}[Z_{t+1} - Z_t \mid \mathcal{F}_t] \ge 0$) for any $\mathcal{F}_t$-measurable choice among valid `CornerStep` moves.

### 1. Klein-4 Automorphism at $s_0^*$ and $s_1^*$
Let $s_0^* = (0^w, 1^w, 0^w, 0^w)$ and $s_1^* = (1^w, 0^w, 0^w, 0^w)$. Both are start states, hence in $\widetilde{\mathrm{mem}}$. The Klein-4 involution $\sigma_{\mathrm{flip}} \circ \sigma_{\mathrm{swap}}(x, y, dv, dh) = (\bar{y}, \bar{x}, dh, dv)$ fixes both $s_0^*$ and $s_1^*$ while swapping `DOWN` and `RIGHT`. Because $\widetilde{\mathrm{mem}}$ and $\tilde{u}$ are Klein-4 invariant, **both** `DOWN` and `RIGHT` satisfy `CornerStep` at $s_0^*$ and at $s_1^*$.

### 2. L-Lemma and Phase 1 Synchronization Bound ($\le 4w$ steps)
From any state $s_0 \in \widetilde{\mathrm{mem}}$, feed target bit $b = 0$ on every `DOWN` step and $b = 1$ on every `RIGHT` step until reaching $s_0^*$. Define
$$L(y, dh) := \min\big(\{i \in \{0, \dots, w-1\} : y[i] = 0 \land dh[i] = 0\} \cup \{w\}\big).$$
- On `DOWN` ($b = 0$): in `cornerRowAux(0, y, dh)`, if $L(y, dh) = w$ then $c_i = 0$ for all $i$, so $\mathrm{carry} = 0$, $dh' = dh$, and $L(y, dh') = w$. If $\ell = L(y, dh) < w$, then $c_i = 0$ and $dh'[i] = dh[i]$ for all $i < \ell$, and $dh'[\ell] = 1$, so $L(y, dh') \ge \ell + 1$.
- On `RIGHT` ($b = 1$, any carry $c_r \in \{0, 1\}$): $y$ shifts left and appends $1$, so if $L(y, dh) = w$ then $L(y', dh') = w$; if $L(y, dh) < w$ then $L(y', dh') \ge \max(0, L(y, dh) - 1)$, and all $0$s of $y$ have index $< w - R$.

Hence $L(y, dh) + R \ge D$ whenever $L(y, dh) < w$. Once $D \ge w$, this forces $L(y, dh) \ge w - R$, which implies $L(y, dh) = w$ forever and $\mathrm{carry} = 0$ on all subsequent `DOWN` steps. Moreover, once $D \ge w$, $x = 0^w$, so `RIGHT` ($b = 1$) leaves $dv$ unchanged. After $w$ further `DOWN` steps ($D = 2w$), $x = 0^w$ and $dv = 0^w$. Then either $\mathrm{cnt}(dh) > 0$ (forcing `RIGHT`) or $dh = 0^w$ (which with $L(y, 0^w) = w$ forces $y = 1^w$, i.e. $s = s_0^*$). Therefore $D \le 2w$, and by symmetry $R \le 2w$, so Phase 1 reaches $s_0^*$ in $\tau_1 = D_1 + R_1 \le 4w$ steps.

### 3. Local-Surgery `ValidCorner` (+1, +1) Upgrade ($\le 4w + 2$ steps)
At $s_0^*$ with consumed prefixes $(A_0, B_0)$ and $cv_0 = ch_0 = C_0$, `ValidCorner` gives $C_0 \le \mathrm{lcs}(A_0, B_0 ++ 1^w)$.
- **Step 2a (1 step):** At $s_0^*$, choose `DOWN` (valid by Section 1) and feed $b = 0$. The automaton stays at $s_0^*$ with unchanged $(C_0, C_0)$, while the true $X$-prefix becomes $A_0 ++ 0^{w+1}$.
- **Step 2b ($\le 4w$ steps):** Feed $b = 1$ on `DOWN` and $b = 0$ on `RIGHT` until reaching $s_1^* = (1^w, 0^w, 0^w, 0^w)$. By Section 2 (flipped $0 \leftrightarrow 1$), $w \le D_2 \le 2w$ and $w \le R_2 \le 2w$.
- **Step 2c ($2w + 1 - R_2$ steps):** At $s_1^*$, choose `RIGHT` (valid by Section 1) and feed $b = 0$ until $R = 2w + 1$. Total steps in Step 2a+2b+2c: $1 + D_2 + (2w + 1) \le 4w + 2$. Total epoch length: $t^*(s_0) \le 8w + 2 = M_{\max} = 98$.
- **Exact gain on all $2w + 1$ exit L-corner cells:**
  - Corner upper bound: starting from `ValidCorner 0 0 [] [] (0^w) (1^w) (0^w) (0^w)` shifted by $C_0$, `valid_corner_down`/`valid_corner_right` give $cv_{\mathrm{end}} = ch_{\mathrm{end}} \le C_0 + \mathrm{lcs}(0^w 1^{D_2}, 1^w 0^R) = C_0 + w$.
  - True LCS lower bound: at $s_1^*$, every vertical-leg prefix $A_{\mathrm{end}} ++ x_{\mathrm{end}}.\mathrm{take}(i)$ ($0 \le i \le w$) has length $|A_0| + 1 + D_2 + i \ge |A_0| + w + 1$, hence contains $A_0 ++ 0^{w+1}$; every horizontal-leg prefix $B_{\mathrm{end}} ++ y_{\mathrm{end}}.\mathrm{take}(j)$ ($0 \le j \le w$) has length $|B_0| + R + j \ge |B_0| + 2w + 1$, hence contains $(B_0 ++ 1^w) ++ 0^{w+1}$. By superadditivity of `lcs`, every cell on both legs has true LCS $\ge \mathrm{lcs}(A_0, B_0 ++ 1^w) + \mathrm{lcs}(0^{w+1}, 0^{w+1}) \ge C_0 + w + 1 \ge cv_{\mathrm{end}} + 1$.
  - Hence upgrading $(cv_{\mathrm{end}}, ch_{\mathrm{end}}) \mapsto (cv_{\mathrm{end}} + 1, ch_{\mathrm{end}} + 1)$ preserves `ValidCorner`, adds $+2$ to $cv + ch$, and leaves the state $s_1^*$ (and $\tilde{u}(s_1^*)$) unchanged.

### 4. Bounded Stopping-Time Submartingale & Limit
Stop an epoch at the first mismatch $b_t \ne g_t$ ($I = 0$) or upon completing Step 2c ($I = 1$, at $\tau = t^*(s_0) \le M_{\max}$). Then $\mathbb{P}(I = 1 \mid s_0) = 2^{-t^*(s_0)}$ and $\mathbb{E}[\tau \mid s_0] = \sum_{k=1}^{t^*(s_0)} 2^{-(k-1)} = 2 - 2^{1 - t^*(s_0)}$, so
$$\frac{2\,\mathbb{P}(I = 1 \mid s_0)}{\mathbb{E}[\tau \mid s_0]} = \frac{1}{2^{t^*(s_0)} - 1} \ge \frac{1}{2^{M_{\max}} - 1} = \delta.$$
Finite-horizon optional stopping gives $\mathbb{E}[(cv_\tau^{\mathrm{up}} + ch_\tau^{\mathrm{up}}) - (cv_0 + ch_0) - (\lambda_0 + \delta)\tau + \frac{2}{\tilde{S}}(\tilde{u}(s_\tau) - \tilde{u}(s_0)) \mid s_0] \ge 0$. Telescoping epochs up to the first epoch time $T_\kappa \ge 2m$ ($T_\kappa < 2m + M_{\max}$) yields
$$\frac{\mathbb{E}[\mathrm{bestLcs}(2m + M_{\max} + 2w)]}{m} \ge \lambda_0 + \delta - \frac{\tilde{K}}{m \tilde{S}},$$
and `[Fra2026]`'s `DiagLimit.lean` (`asymptotic_total_lower_of_diag_bound`) gives $C_{31a} \ge \lambda_0 + \delta$.

## Verification & Checksums

Run the standalone zero-float pure-stdlib verifier:
```bash
python3 -W error verify_c31a_lb_v2.py
```
- Runtime: ~0.11s on ARM64 macOS
- AST audit: `0` float literals/calls, `0` asserts
- Planted-error negative controls refused: `7/7`

SHA-256 digests:
- `certificate.json`: `41445287fde34a84a2ea495dfa79cda4a1824ee058bb534fcaf52d2bcb4c2a9b`
- `verify_c31a_lb_v2.py`: `332fa77ec5e78ed602f8ae8bb0ad4aa8d75e54014a02a1da99215a04a15caf40`
