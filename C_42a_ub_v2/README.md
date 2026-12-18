# C_42a Upper Bound Certificate (v2)

Strict, zero-float certified upper bound on Turan's pure power sum constant $C_{42} = \limsup_{n \to \infty} R_n$ (problem `42a` on `teorth/optimizationproblems`), strictly improving the live record `[NW2026-42a]`.

## Certified Result

| Quantity | Value |
|---|---|
| **New certified upper bound** | **`C_42a <= 6863607423 / 10000000000 = 0.6863607423`** |
| Certified functional upper bound $F_{\text{upper}}$ | `0.686360742141351` (`F_upper < T`, margin `+1.58649e-10`) |
| Previous live record `[NW2026-42a]` | `0.68636074237*` (`F < 0.686360742362`, $N = 147{,}456$ cells) |
| **Strict improvement vs `[NW2026-42a]`** | **`-7.0e-11`** (`0.6863607423 < 0.68636074237`) |
| Certified numerator upper bound $\|p(1)\|_{\text{upper}}$ | `177080584567816262 / 10^18` |
| Certified denominator lower bound $D_{\text{lower}}$ | `257999290599502298 / 10^18` |
| Grid size | $N = 8192$ uniform cells ($18\times$ fewer cells than `[NW2026-42a]`) |
| Certificate size | `608 KB` (`cert_c42a_ub_v2.json.gz`) |

## Proof Architecture (Bakeas Theorem A, Lipschitz Form)

By Bakeas's Theorem A (`[Bak26]`, Lipschitz/arbitrary-knot form in `teorth/optimizationproblems` PR #305), for any Lipschitz function $s : [0, 1/2] \to \mathbb{C}$ with $\gamma = s(0)$, $a = \operatorname{Re}(\gamma) > 0$, $\sup_{t \in [0, 1/2]} |s(t)| \le T$, and $d(t) = \gamma - s(t)$ on $(0, 1/2]$, $d(t) = \gamma$ on $(1/2, 1]$ satisfying $\sup_{t \in [0, 1]} |d(t)| < 1$:
- The Volterra integral equation $t\rho(t) = d(t) + \int_0^t d(u)\rho(t - u)\, du$ has a unique bounded continuous solution $\rho$ on $[0, 1]$.
- Defining $p(t) = t^{-\gamma} + \int_0^t (t - v)^{-\gamma}\rho(v)\, dv$, we have $C_{42} \le \max(T, F)$ where
  $$F = \frac{|p(1)|}{\int_0^{1/2} |p(t)| / (1 - t)\, dt}.$$

In our certificate:
1. **Exact continuous piecewise-polynomial $d(t) = \gamma - s(t)$** on $N/2 = 4096$ uniform cells (degree $20$ on cells $0\dots 15$ via exact quadratic-Taylor phase construction from L-BFGS-optimized degree-$10$ Lobatto spline; $C^1$ cubic Hermite on cells $16\dots 4095$ from a degree-$24$ Chebyshev smoothing of the outer knots). Exact endpoint continuity, $\operatorname{Re}(\gamma) > 0$, $|s(t)|^2 \le T^2$ everywhere on $[0, 1/2]$, and $\sup |d(t)| < 1$ are certified via exact integer arithmetic and recursive Bernstein positivity, yielding identically zero $d$-approximation error ($\varepsilon_d \equiv 0$).
2. **Exact Kronecker convolution & residuals**: A rational piecewise-polynomial trial density $\tilde\rho$ (degree $31$ on cell $0$, degree $23$ on cells $1\dots 23$ and $4096\dots 4119$, degree $8$ on cells $24\dots 191$ and $4120\dots 4223$, degree $3$ elsewhere, scaled by $S_{\text{conv}} = 10^{14}$) is plugged into the Volterra operator via exact 2D byte-packed signed Kronecker integer convolutions (`L` in $\xi$, `U` in $1-\xi$). Cell residuals $R_k$ and cell-$0$ divided residual $R_{0,\text{div}} = 7.77 \times 10^{-13}$ are bounded via exact Bernstein subdivision.
3. **Comparison majorant**: Exact integer forward induction bounds $E_k \ge \sup_{I_k} |\rho(t) - \tilde\rho(t)|$ ($E_0 = 8.36 \times 10^{-13}$, $E_{\text{end}} = 1.28 \times 10^{-11}$), giving rigorous perturbation bounds $\delta_{|p(1)|} = 2.09 \times 10^{-11}$ and $\delta_D = 1.67 \times 10^{-11}$.
4. **Certified numerator & denominator**: $|p(1)|_{\text{upper}}$ is bounded via exact fixed-point interval arithmetic at scale $S_{\text{EF}} = 10^{22}$; $D_{\text{lower}}$ is certified via degree-$4$ unit-modulus phase weights $|u_k (1 + i\theta - \theta^2/2 - i\theta^3/6 + \theta^4/24)| \le 1$ ($|\theta| \le 2\sqrt{2}$) on $16$ sub-cells for cell $0$, $4$ sub-cells for cells $1\dots 7$, and $1$ cell for $8\dots 4095$.
5. **Exact rational cross-multiplication**: $|p(1)|_{\text{upper}} \cdot T_{\text{den}} < T_{\text{num}} \cdot D_{\text{lower}}$ holds strictly in pure integer arithmetic, certifying $F_{\text{upper}} \le 0.686360742141351 < 0.6863607423 = T$, hence $C_{42} \le 6863607423 / 10000000000$.

## Files & SHA-256 Checksums

- `cert_c42a_ub_v2.json.gz`: `5d10b339c53a38dc5d7b7e40fea122bef82d2d5abb177bbec0606616682017da`
- `verify_c42a_ub_v2.py`: `1d72468a94173c8864d6a7b345a2a826be46b4b58c974da71bc261d3c99630a0`
- Generator sources (not needed for verification): `lbfgs_spline.cpp`, `spline_N8192_K10.txt`, `prep_d_and_rho0.py`, `solve_volterra_v2.cpp`, `pack_cert_v2.py`

## Verification

Run the standalone pure-stdlib zero-float Python 3 verifier:

```bash
python3 -W error /Users/ntiruviluamala/math-wave/records/C_42a_ub_v2/verify_c42a_ub_v2.py
```

Expected output (exit code `0`, `0` AST float literals, `0` `float()` calls, `0` `assert` statements, `6/6` planted-error negative controls refused):

```text
Certificate: cert_c42a_ub_v2.json.gz  SHA-256: 5d10b339c53a38dc5d7b7e40fea122bef82d2d5abb177bbec0606616682017da
AST Audit: float_literals=0, float_calls=0, asserts=0
[Stage 1] Exact poly d(t) certified: continuity OK, |s(t)|<=T OK on all 4096 cells, max|d|=686360742300000000/10^18 < 1 (0.07s)
[Stage 2] Exact Kronecker convolutions done (6.62s)
[Stage 3a] R0_div=777239/10^18 | 1..15=2911566, 16..511=1203453, 512..4095=789290, 4096..4111=1394512, 4112..4351=195026, 4352..8191=647333 | top5=[(1203453, 24), (903856, 25), (875870, 30), (831761, 26), (789290, 192)] (2.64s)
[Stage 3b] Majorant OK: E_0=836472/10^18, E_end=12775103/10^18, d|p1|=20898616/10^18, dD=16718087/10^18 (0.05s)
[Stage 4] |p(1)|_upper = 177080584567816262 / 10^18 (0.96s)
[Stage 5] D_lower = 257999290599502298 / 10^18 (cell0=268113926346801, 1..7=1371206575487179, 8..4095=256359970114386404, far_tail=6318521, w_trunc=12570018) (8.39s)
[Stage 6] F_upper = 0.686360742141351 vs T = 0.686360742300000 (margin = 158649 / 10^15, elapsed = 19.51s)
PASS: CERTIFIED C_42a <= 6863607423/10000000000 (F_upper <= 0.686360742141351, margin 158649/10^15)

Running planted-error negative controls...
  [NEG CONTROL REFUSED] T below F: Hypothesis |gamma| <= T failed
  [NEG CONTROL REFUSED] d_poly discontinuity: Continuity of d(t) failed at cell boundary 1
  [NEG CONTROL REFUSED] Re(gamma) <= 0: Hypothesis a = Re(gamma) > 0 failed: gr=-1000
  [NEG CONTROL REFUSED] |s(t)| > T on cell 100: Hypothesis |s(t)| <= T failed on cell 100
  [NEG CONTROL REFUSED] |u_k| > 1: Unit-modulus check |u|^2 <= 1 failed at k=64, sub=0
  [NEG CONTROL REFUSED] corrupted rho: Cell 0 residual too large: R0_div=103546230481958750025/10^18 >= 1
Negative controls refused: 6/6

ALL CHECKS PASSED
```
