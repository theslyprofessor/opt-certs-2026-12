# C_68a (Korenblum's Constant) Lower Bound Certificate: 527551/1000000 = 0.527551

## Result Summary

This bundle certifies the improved lower bound for Korenblum's constant $C_{68} = \kappa$ on the Bergman space $\mathcal{A}^2(\mathbb{D})$:

$$
C_{68} \ge \frac{527551}{1000000} = 0.527551
$$

within the contractive-multiplier annular Hardy-space moment framework of [Wik2026b] (Frank Wikstrom, arXiv:2611.39110v1, Theorems 1.2, 4.6, 5.1, and Lemma 6.1).

## Comparison Against Prior Records

| Bound | Reference | Direction | Delta vs. This Certificate |
| ----- | --------- | --------- | -------------------------- |
| `0.52755*` | `[Wik2026b]` | Lower | `+1.000e-6` |
| `0.527550005*` (`105510001/200000000`) | `[Tir2026-68a]` | Lower | `+9.950e-7` |
| `0.5275503*` | `[NW2026-68a]` | Lower (prior live record) | `+7.000e-7` (3.33x the `[NW2026-68a]` gain over `[Wik2026b]`) |
| `0.527551` (`527551/1000000`) | **This certificate** | **Lower (new record)** | baseline |
| `0.6778994` | `[Wang2008]` | Upper (live record) | unchanged |

## Method

Starting from the `[Wik2026b]` moment-duality LP at $R = 99999/100000 = 0.99999$, we jointly re-optimized both atom locations and weights via column generation (Remez-style golden-section refinement of continuous radial and kernel reduced-cost peaks) paired with full-degree row generation (cutting planes over all $k \in [0, 3.4 \times 10^6]$). The resulting exact terminating-decimal certificate uses **28 radial atoms** on $[c^2, R]$ (with $t_0 = c^2 = 0.278310057601$ and $t_{27} = R = 0.99999$) and **726 kernel atoms** on $(0, \infty)$.

## Exact Verification Metrics

Command:
```bash
python3 -W error verify_c68a_v2.py
```

- **Runtime**: `5.594 s` (exit code `0`, `-W error` clean)
- **AST Audit**: `0` float literals, `0` `float()`/`complex()` calls, `0` banned imports, `0` `assert` statements
- **Geometry (260-bit pure-rational directed intervals)**:
  - $\gamma_R \in [8.7520968972 \times 10^{-3}, 8.7520968972 \times 10^{-3}]$
  - $\hat{\nu}(1520) \le 2.11166 \times 10^{-50}$
- **Exact Low Degrees ($0 \le k \le 1519$, all 726 kernel atoms)**:
  - $\min A_k / \tau_k \ge 5.617 \times 10^{-9}$ at $k = 0$
  - $\min B_k / \tau_k \ge 5.240 \times 10^{-9}$ at $k = 19$
- **Point-by-Point Zero-Float ISO C99 `u128` (`2^{116}`-scale) Sweep**:
  - `3,397,796` $A_k$ degrees ($1520 \le k \le 3{,}399{,}315$): $\min A_k / \tau_k \ge 4.957794 \times 10^{-9}$ at $k = 29{,}093$
  - `2,228,803` $B_k$ degrees ($1520 \le k \le 2{,}230{,}322$): $\min B_k / \tau_k \ge 5.064318 \times 10^{-9}$ at $k = 63{,}560$
- **Independent 260-bit Pure-Rational Python Spot Checks**:
  - $k = 29{,}093$: $A_k / \tau_k \ge 4.9577946 \times 10^{-9}$, $B_k / \tau_k \ge 3.9744666 \times 10^{-7}$
  - $k = 63{,}560$: $A_k / \tau_k \ge 2.5493043 \times 10^{-7}$, $B_k / \tau_k \ge 5.0643188 \times 10^{-9}$
- **Infinite Analytic Tails (260-bit pure-rational)**:
  - Tail A ($k \ge k_A = 3{,}399{,}316$): exact $w_R (k_A + 1) > R$
  - Tail B ($k \ge k_B = 2{,}230{,}322$, $r_1 = 999998/1000000$, $r_2 = 999999/1000000$): $\text{LHS} \ge 1.0112932 \times 10^{-16} > \text{RHS} \le 9.5586935 \times 10^{-17}$
- **Planted-Error Negative Controls**: `6/6` strictly rejected (`c = 0.52756`, radial weights $\times (1 - 10^{-7})$, radial weights $\times (1 + 10^{-7})$, dropped first kernel atom, degraded $\gamma_R$ by $-10\%$, tighter $c = 0.5275511$)

## Bundle Files and SHA-256 Checksums

| File | SHA-256 |
| ---- | ------- |
| `c68a_v2_cert.json` | `bd3e79fc2f9550be5b2482430a61a9b47af97864ca27158eca40a1764b3344dc` |
| `c68a_v2_sweep_u128.c` | `2dc02b2c4085fa8bf94be9c019d337b994882603dd863ad4a4008545b909ec69` |
| `verify_c68a_v2.py` | `7f69d1742968102a94f5088acc2008d4a078d9cf412ad3c19bc8b770edd05c7b` |
| `c68a_v2_receipt.json` | generated on run by `verify_c68a_v2.py` |
