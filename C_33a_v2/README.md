# C_33a v2: Lower Bound for the Binary Ihara Constant A(2)

## Certified Result

$$
A(2) \ge \frac{8578285004515230}{24005244262097521} = 0.357350456877445658\ldots
$$

- **Live record (`SDP2026-33a`)**: `16382 / 45843` (`0.357350086163645486...`), gain `+3.707138e-7` (5.66x larger than PR #1102's gain)
- **Open PR #1075 (`d3lefts`)**: `3495250 / 9781023` (`0.357350146298602918...`), gain `+3.105788e-7`
- **Open PR #1102 (`Tir2026-33a`)**: `9007199254740990 / 25205528006163757` (`0.357350151623023747...`), gain `+3.052544e-7`

## Mathematical Proof and Structural Upgrades

This construction builds on the Lean-formalized elliptic-base and degree-8 restricted Lie framework of Brian Yu (`SDP2026-33a`, `spiderduckpig/binary-ihara` commit `7e4ddc8ab6fab79b7819471c993e946e16a5ea4d`). Over the elliptic curve $y^2 + y = x^3 + x$ over $\mathbb{F}_2$ (5 split rational points, 1 ramified degree-7 place above $x^7 + x + 1$, upper ramification cut $z = a/b \in [191/64, 3)$), `Three.layers` yields covers of unbounded degree $d$ with at least $5d$ rational points and genus $d \le g \le 1 + \frac{7}{2}(1+z)d$, hence $A(2) \ge \frac{10}{7(1+z)}$, whenever $0 < t < 1$ and the local cost bound $R$ satisfy $1 - 3t + 7R < 0$.

Previous follow-ups (PR #1075 and PR #1102) kept the local PBW estimates of `SDP2026-33a` fixed and only re-optimized the periodic binary cut. Here we introduce two structural upgrades to the degree-8 PBW frames inside the exact same five degree-8 relation templates `words0..words4` (`Eight/Raw/Data.lean`, valid for every cut $z \ge 191/64$ by `Eight/Raw/Labels.lean` and `Eight/Raw/Fold.lean`):

### 1. 40-Slot Degree-8 `Double` PBW Frame for $\operatorname{ideal}(z_0) \sqcup \operatorname{ideal}(z_1)$

In `Eight/Double.lean` and `Eight/Prices/A.lean`, the first-delay ideal $U = \operatorname{ideal}(1, z_0) \sqcup \operatorname{ideal}(1, z_1)$ at every terminal companion ($p = 0$) was bounded using only 5 restricted Lie elements through degree 2 ($a, b, a^2, b^2, [a, b]$), giving $A_{\text{old}}(t) = (1+t)^2(1+t^2)^3$.

Inside the restricted Lie subalgebra $\mathcal{L}(a, b) \subseteq U$ (generated from $a = z_0, b = z_1$ via squaring and commutators, so every element belongs to $U$ at its homogeneous degree by `Masks.sq` and `Masks.comm`), we exhibit 40 linearly independent elements through degree 8 with degree multiplicities $(2, 3, 2, 4, 3, 5, 7, 14)$ at degrees $1, \dots, 8$, yielding:

$$
A_{\text{new}}(t) = (1+t)^2 (1+t^2)^3 (1+t^3)^2 (1+t^4)^4 (1+t^5)^3 (1+t^6)^5 (1+t^7)^7 (1+t^8)^{14}.
$$

Each of the 40 slots is certified by an explicit $\{0, 1\}$-supported word probe passing the exact cancellation test `Eight/Coordinate/Test.lean` (`cancel`) against all 35 cyclic translates `folded(s, j)` ($0 \le s < 7, 0 \le j < 5$), and the $40 \times 40$ probe-slot pairing matrix over $\mathbb{F}_2$ is the exact identity matrix. At Brian Yu's original cut ($z = 24554/8191, t = 22/51$), this upgrade alone improves $1 - 3t + 7R$ by 7.4x (from $-6.39 \times 10^{-7}$ to $-4.74 \times 10^{-6}$).

### 2. 28-Slot Degree-8 `Side` PBW Frame ($m \le \min(v, 6)$)

In `Eight/Data.lean`, the side ideal $\operatorname{side}(F, z, v) = \bigsqcup_{m \le \min(v, 3)} \operatorname{ideal}(F, m+2, \operatorname{iter}(z, v, m))$ capped $m$ at $3$ (22 slots, `count(v) = min(6*(v+1), 22)`), although `Eight/Kernel.lean` (`kernel_initial`) and `Eight/Back.lean` (`back_initial`) already hold for all $m \le v \le k$.

Removing the artificial cap to $m \le \min(v, 6)$ adds 6 new degree-$\le 8$ restricted Lie elements using the remaining residues $f = z_{v-4}$ (residue 3), $g = z_{v-5}$ (residue 2), and $b = z_{v-6}$ (residue 1 by 7-periodicity):
- $v \ge 4$ ($m = 4$): $F = \operatorname{iter}(z, v, 4)$ (deg 6), $[F, b]$ (deg 7), $[F, b^2]$ (deg 8), with 1-word probes `(0,3,3,4,5,6)`, `(0,3,3,4,5,6,1)`, `(0,3,3,4,5,6,1,1)`.
- $v \ge 5$ ($m = 5$): $G = \operatorname{iter}(z, v, 5)$ (deg 7), $[G, b]$ (deg 8), with 1-word probes `(0,2,2,3,4,5,6)`, `(0,2,2,3,4,5,6,1)`.
- $v \ge 6$ ($m = 6$): $H_6 = \operatorname{iter}(z, v, 6)$ (deg 8), with 1-word probe `(0,1,1,2,3,4,5,6)`.

This gives slot counts $(6, 12, 18, 22, 25, 27, 28)$ for $v = 0, 1, 2, 3, 4, 5, \ge 6$, certified by 28 probes passing `cancel` on all 35 translates `folded(s, j)` and exact $28 \times 28$ identity pairing over $\mathbb{F}_2$. Combined with Upgrade 1, the score at Brian Yu's cut reaches $-5.18 \times 10^{-6}$ (8.1x original slack).

### 3. Period-54 Binary Cut Unlocking Bit 18

With the increased slack, bit 18 unlocks (versus bit 20 in PR #1102 and bit 22 in `SDP2026-33a`). Setting $t = 503/1166$, $p_0 = 9$, and periodic gaps

$$
[3, 1, 5, 3, 2, 3, 2, 2, 5, 4, 3, 1, 4, 2, 2, 3, 9]
$$

gives period $P = 54$, $r = 17$ occupied bits per period, weight shift $P - r = 37$ per period, $\max(\text{gaps}) = 9 \le 9$ (preserving $p \le 9$ and `hk : 10 <= k` on every companion), and cut

$$
z = \frac{18000444758936860}{6004799503160661} \ge \frac{191}{64}.
$$

Exact rational evaluation yields $1 - 3t + 7R = -1.22132 \times 10^{-13} < 0$, certifying $A(2) \ge \frac{10}{7(1+z)} = \frac{8578285004515230}{24005244262097521}$.

## Files

- `certificate.json` (21 KB): Self-contained certificate containing the 5 raw degree-8 templates `words0..words4`, all 40 Double Lie ASTs and probes, all 28 Side Lie ASTs and probes, and the period-54 cut parameters.
- `verify_c33a_v2.py`: Standalone pure-stdlib zero-float Python 3 verifier (zero float literals, zero `float()`, zero `assert`).

## Verification

```bash
python3 -W error verify_c33a_v2.py
```

Runs in ~0.12 s with 0 warnings, self-audits its AST, verifies all 40 Double slots and probes, all 28 Side slots and probes, all 153 cut entries across two full periods (injectivity, `rawOrder`, companion distance windows, `weight_shift`, `coin_shift`, `distance_shift`), exact rational `1 - 3t + 7R < 0`, and 8/8 planted-error negative controls.
