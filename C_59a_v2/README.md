# C_59a: 100-Digit Certified Upper Bound for the Bohr Radius of the Bidisc

## Record Summary

- **Constant**: $C_{59} = K_2$ (Bohr radius of the bidisc $\mathbb{D}^2$).
- **New Certified Upper Bound**:
  $$K_2 < 0.3028252794909875948218341940631738557256672769117227532257507837938813995943003792847868638896665989$$
  (100 certified decimal digits, proved via exact evaluation at $r_{\text{strict}} = r_{\text{bound}} - 10^{-102} < r_{\text{bound}}$).
- **Previous Live Upper Bound (`[Tir2026-59a]`)**:
  $$0.302825279490987594821834194063173855725667276911722753225751$$
  (60 decimal digits).
- **Strict Improvement**:
  $$\Delta_{\text{UB}} = r_{\text{Tir2026}} - r_{\text{new}} \approx 2.162061186004056996207152131361103334011 \times 10^{-61}$$
  adding 40 additional certified decimal digits and also certifying an explicit finite Schur-class witness $f_E \in S_2$ with $E = 10^{105}$ (removing any $E \to \infty$ continuity caveat).
- **Current Lower Bound (`[NW2026-59b]`)**: $0.302825260034^*$ ($5202498353 / 2^{34}$, degree-14 Agler-Herglotz SDP).

## Proof Architecture

1. **Exact Unitary Two-State Herglotz Function**:
   Take the 55-digit rational parameter
   $$t = 0.3558954454464402697779370504172658224381627121283136973 = \frac{p}{q},$$
   and set $c = q^2 - p^2$, $s = 2pq$, $\mathrm{den} = p^2 + q^2$. The $2 \times 2$ matrix
   $$U = \frac{1}{\mathrm{den}} \begin{pmatrix} c & i s \\ i s & c \end{pmatrix}$$
   is verified exactly unitary ($M^* M = \mathrm{den}^2 I$, $c^2 + s^2 = \mathrm{den}^2$). With unit vector $v = (1, 1)^T / \sqrt{2}$ and $\Delta = \mathrm{diag}(z, w)$, the Herglotz function
   $$H(z, w) = 1 + 2 v^* U \Delta (I - U \Delta)^{-1} v = \frac{\mathrm{den} + i s (z + w) - \mathrm{den}\, zw}{\mathrm{den} - c(z + w) + \mathrm{den}\, zw} = \frac{N(z, w)}{D(z, w)}$$
   satisfies $H(0,0) = 1$ and $\operatorname{Re} H(z, w) > 0$ on $\mathbb{D}^2$.
2. **Exact-Integer Majorant Lower Bound (Degree 200, 20,300 Nonconstant Terms)**:
   The verifier cross-checks the $2 \times 2$ Gaussian-integer matrix state recursion against the symmetric scalar recurrence through degree 10, verifies swap symmetry $H_{j,k} = H_{k,j}$, and computes a rigorous exact-integer lower bound (using downward bit-shifts on numerators and upward bit-shifts on denominators, plus verified integer square roots) on
   $$\sum_{1 \le j+k \le 200} |h_{j,k}| r_{\text{strict}}^{j+k} \ge 1 + 4525401887222033 \times 10^{-115} > 1.$$
3. **Explicit Finite Schur Witness ($E = 10^{105}$)**:
   Since $\operatorname{Re} H > 0$ on $\mathbb{D}^2$, $f_E(z, w) = \frac{E D - N}{E D + N} = \frac{E - H}{E + H}$ satisfies $|f_E| < 1$ on $\mathbb{D}^2$ ($f_E \in S_2$). Writing $H = 1 + g$ with $|g_{j,k}| \le 2$ (Caratheodory bound on $\mathbb{D}^2$), $\|g\|_{1, r_{\text{strict}}} \le \frac{2 r (2 - r)}{(1 - r)^2} < 3$ at $r_{\text{strict}} < 31/100$, and submultiplicativity of $\|\cdot\|_{1, r}$ yields
   $$\|f_E\|_{1, r_{\text{strict}}} - 1 \ge \frac{2}{(E+1)^2} \left( E (\|g\|_{1, r_{\text{strict}}} - 1) - 1 - \frac{9 E}{E - 2} \right) > 0,$$
   verified in exact integers at $E = 10^{105}$. Hence $K_2 \le r_{\text{strict}} < r_{\text{bound}}$.

## Verification & Audit

Run:
```bash
python3 -W error verify_c59a_v2.py
```

- **Runtime**: ~5.3 seconds (pure Python 3 stdlib, zero external dependencies).
- **AST Audit**: `0` float literals/calls, `0` `assert` statements, `0` floating-point module imports.
- **Calibrations**: Replays `[Feng2026g]` (39 digits, degree 94) and `[Tir2026-59a]` (60 digits, degree 128).
- **Planted-Error Negative Controls**: `7/7` rejected (`NC1` radius 1 ULP below root at digit 100, `NC2` non-unitary matrix perturbation, `NC3` corrupted denominator, `NC4` degenerate color partition, `NC5` insufficient degree 128, `NC6` insufficient finite Schur parameter $E = 10^{50}$, `NC7` non-strict radius $r_{\text{strict}} = r_{\text{bound}}$).

## Artifact SHA-256 Checksums

- `cert_c59a_v2.json`: `a3e7227b346583ce72c9a7ccbf52842315305311696275b231697362daaf719f`
- `verify_c59a_v2.py`: `54fcf8e4fafd520837e0c7a2d550bfa9c6cb089f6ef522d48232780521d97af8`
