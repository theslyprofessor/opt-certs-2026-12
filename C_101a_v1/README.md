# Constant 101a (Erdos-Gyarfas Balanced-Coloring Cutoff): Improved Upper Bound $R \le 1{,}750$

## Result

We establish an improved uniform upper bound for Constant 101a (the cutoff $R$ for the Erdos-Gyarfas balanced-coloring conjecture, Erdos Problem #617):

$$R \le 1{,}750$$

strictly improving the live upper bound $R \le 1{,}760$ of [Sne617k] (15 Dec 2026) by 10.

- **Exact rational certificate**: `certificate_1750.json` (SHA-256 `003414a445ec4c89e41305845b63d36c781f386fdcc8f6aef680517c28ede88f`, all parameters stored as exact integer numerators over $10^9$ or $10^{12}$, zero floats).
- **Zero-float verifier**: `verify_c101a.py` (SHA-256 `ca847727952bdb0b6ca1e42f5a308723f231d8e428e9fcf31857c44cd56e9e47`, pure Python `fractions.Fraction` + `int`, AST-audited zero float literals / `float()` / `math` / `numpy` imports).
- **Schedule statistics**: 47 blocks (ranks 3..11: 1 block each; rank 12: 28 blocks; rank 13: 10 blocks), 305 rows, 30,500 exact rational root witnesses, final tail bound $T(14) < -9127/10000000 = -0.0009127 < 0$.
- **Verifier runtime**: 16.94s (positive certificate), 17.49s total (AST audit + certificate + 7/7 negative controls).
- **Planted-error negative controls**: 7/7 rejected (`NC1_corrupt_root_low`, `NC2_corrupt_sparse_p0`, `NC3_mass_below_one`, `NC4_R_below_1750_cover`, `NC5_illegal_rank_jump`, `NC6_unclosed_final_tail`, `NC7_inflated_price_a`).

## Mathematical Proof Overview

We build directly on the Lean-verified graph reduction, ordered private cliques, three-row deficit covers, and extension framework of [Til617a] and [Sne617k].

### 1. Reused Lean-Verified Three-Row Covers ($r \ge 1{,}750$)

In [Sne617k] (`LowThreeRow1750.lean`, `LowNewRankCover.lean`, `LowHighRankCover.lean`, `LowHighRankResult.lean`), the two finite rational covers are already proved in Lean 4 for **all** $r \ge 1{,}750$ (using $e = 1/(r-1) \le 1/1749 < 572/10^6$ and $e + e^2 < 573/10^6$):

1. Unconditionally: $b_1 + b_2 + b_3 > \frac{417}{1000}(r - 1)$, hence $T(3) = \sum_{i > 3} b_i / r < \frac{583}{1000}$.
2. Under $b_3 > \frac{36}{1000}(r - 1)$: $b_1 + b_2 + b_3 > \frac{436}{1000}(r - 1)$, hence $T(3) < \frac{564}{1000}$.

We reuse both Lean-verified covers verbatim with zero changes.

### 2. Delayed $Z > 36/1000$ Switch

In [Sne617k], the switch to $T(3) < 564/1000$ was triggered only if block 0 ($N = 3$) achieved $a_0 > 36/1000$. At $r = 1{,}750$, block 0 achieves $a_0 \approx 0.035959 < 0.036$, yielding $T(4) < 583/1000 - a_0$.

If any block at rank $N \ge 3$ fails with price $a > 36/1000$, then $b_{N+1}/r > 36/1000$. By nonincreasing order of deficits, $b_3 \ge b_{N+1} > \frac{36}{1000} r > \frac{36}{1000}(r - 1)$. Thus `LowHighRankCover` applies immediately from block 1 ($N = 4$, $a_1 > 0.0361 > 0.036$), giving $T(3) < 564/1000$ and $T(k) < 564/1000 - (k - 3) a$ for every subsequent block.

### 3. Convex-Endpoint Refinements (`tierEnds`, `costEnds`, `refineJ`, `feeEnds`)

In [Sne617k] Section 3 (`LowTry1760FeeEnds.lean`), evaluating the quadratic excess error and the $O(1/r)$ load error at the **same** actual remaining-set excess $d \in [-\eta, x]$ yielded a convex function of $d$ bounded by its values at the endpoints $\{-\eta, x\}$. However, `LowNewArithmetic.lean` only applied this principle to `refineJ`, leaving `tierBill` (used in `pairOk`, `heavy`, `checkA`), `cost(t, j)` ($j \in \{1, 2\}$), and `starBand`'s `fee` evaluating the quadratic term at $d = -\eta$ and the load term at $d = x$ separately.

We extend the exact same convex-endpoint principle to all four:

1. **`tierEnds` (refining `LowTry1760TierCost.lean` / `LowTry1760SpecialCount.lean` / `LowTry1760SpecialSquare.lean`)**:
   At the actual excess $d \in [-\eta, x]$, `Charges.bound` + `completeShifts` gives
   $$2(T - U) \le \frac{(u d - l - s - r)^2}{v} - s^2 - r^2 + \rho\Big((P + \mathrm{load}_O + i + i')^2 - H - i^2 - (i')^2\Big)$$
   where $0 < v \le 1$, $u \ge 0$, $0 \le \rho \le e$, $0 \le s \le h = j a$, $0 \le r \le k = k_{\mathrm{slot}} a$, $0 \le i \le j$, $0 \le i' \le k_{\mathrm{slot}}$.
   By `tightSum` and `tightMoment` (`LowTry1760TightLoad.lean`), at the actual $d$, $0 \le \mathrm{load}_O \le q(d)$ for either affine load bound $q(d) = c(1 + d - u_{\mathrm{pen}}) + b$ (namely $(t.c, 0)$ or $(t.\mathrm{base}, \max(0, t.\mathrm{perA} - t.\mathrm{base})A)$), and $0 \le l \le L_{\max}(d)$ for either $L_{\max}(d) = \mathrm{land} = \min(a Q, t.\mathrm{cap} \cdot A)$ or $L_{\max}(d) = a \cdot q(d)$.
   For fixed $d$:
   - If $u d - l - s - r \ge 0$, then $0 \le u d - l - s - r \le u d$, so $(u d - l - s - r)^2 / v - s^2 - r^2 \le (u d)^2 / v$.
   - If $u d - l - s - r < 0$, then $0 < l + s + r - u d \le L_{\max}(d) + s + r - u d$, so $(u d - l - s - r)^2 / v - s^2 - r^2 \le \phi(s, r) := (L_{\max}(d) + s + r - u d)^2 / v - s^2 - r^2$. Since $0 < v \le 1$, $\partial_{ss}\phi = \partial_{rr}\phi = 2/v - 2 \ge 0$, so $\phi$ is separately convex in $s \in [0, h]$ and $r \in [0, k]$ and is maximized at a corner $(s_0, r_0) \in \{0, h\} \times \{0, k\}$.

   Hence
   $$2(T - U) \le G_{q, L_{\max}}(d) := \max\!\left(\frac{(u d)^2}{v},\; \max_{\substack{s_0 \in \{0, h\}\\ r_0 \in \{0, k\}}} \left(\frac{(L_{\max}(d) + s_0 + r_0 - u d)^2}{v} - s_0^2 - r_0^2\right)\right) + e\Big((P + q(d) + j + k_{\mathrm{slot}})^2 - H - j^2 - k_{\mathrm{slot}}^2\Big).$$
   Because $L_{\max}(d) - u d$ and $q(d)$ are affine in $d$, $v > 0$, and $e \ge 0$, every term in the maximum and the $e$-term are convex quadratics in $d$. Therefore $G_{q, L_{\max}}(d)$ is convex on $[-\eta, x]$, so $G_{q, L_{\max}}(d) \le \max(G_{q, L_{\max}}(-\eta), G_{q, L_{\max}}(x))$. Taking the minimum over the valid affine pairs $(q, L_{\max})$ (and the original bound) is valid.

2. **`costEnds` (for `cost(one, 1)` and `cost(two, 2)`)**:
   Same convex-endpoint bound for $\max(d^2, (j a + L_{\max}(d) - d)^2 - j a^2) + e((K + j + q(d))^2 - K - j)$ over $d \in [-\eta, x]$.

3. **Affine width in `refineJ`**:
   In addition to constant width $\mathrm{land}$, the affine width $t \cdot a \cdot q(d)$ is valid at the actual $d$ and yields a convex quadratic in $d$.

4. **`feeEnds` (for `starBand` `fee`, refining `LowTry1760ScaleFee.lean`)**:
   For fixed $\alpha = \min(1, L Q_0 / K) \in (0, 1]$, $(\alpha(-d) + D\rho)^2 + e((\alpha K + T)^2 - \alpha^2 K) \le \max((\alpha d)^2, (L_{\max}(d) - \alpha d)^2) + e((\alpha K + L q(d))^2 - \alpha^2 K)$ is convex on $[-\eta, x_1]$.

5. **Finer rational $t$-grid**:
   `Charges.pair`, `Charges.solo`, and `Charges.own` hold for any rational $t \in (0, 1)$; checking $t \in \{i/100\}$ (starting with multiples of $5/100 = 1/20$) sharpens the witness selection with zero change to the underlying theorems.

## Reproduction

```bash
python3 verify_c101a.py certificate_1750.json
```
