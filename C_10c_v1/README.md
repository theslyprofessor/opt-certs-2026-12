# Constant 10c (Spencer Discrepancy Constant) Upper Bound: `C_10c <= 2.698619032`

Exact rational upper bound:

$$C_{10c} \le \frac{337327379}{125000000} = 2.698619032$$

holding for all $n \ge 1$ and every $A \in [-1, 1]^{n \times n}$.

- **Live incumbent beaten**: `[NW2026-10cB]` (`2.698640087*`, 17 Dec 2026)
- **Strict improvement**: `4211 / 200000000 = 0.000021055` (over 11x larger than `[NW2026-10cB]`'s gain over `[Smi2026-10c]`)
- **Upstream Lean 4 foundation (unmodified, SHA-256 pinned)**: Evan Sinclair Smith, `evnsnclr/spencer-10c-palomar @ c4ab46a458135ea1c08948d169cabb946203580a` (`A269956` early descent + `P15` compact terminal barrier)

## Mathematical Sharpening

In Smith's `Spencer/Legendre/Switch.lean`, `Barrier.comparison` bounded the extended barrier potential `p_ext = (P15.raw.extend b l k).p` at the upper margin `(c + |y|)/sqrt(v)` by clamping at `b = 5.5`:

$$p_{\text{ext}}\!\left(\frac{c + |y|}{\sqrt{v}}\right) \le p_{\text{ext}}\!\left(\min\!\left(b,\, T + \frac{|y|}{\sqrt{v}}\right)\right).$$

Because `Compact.antitone` (`Spencer/Legendre/Outside.lean`) already proves `AntitoneOn (m.extend b l k).p (Ici a)` on all of $[a, \infty)$, and $T \le c/\sqrt{v}$ directly implies $a \le T + |y|/\sqrt{v} \le (c + |y|)/\sqrt{v}$, the `min b` clamp can be dropped entirely:

$$p_{\text{ext}}\!\left(\frac{c - y}{\sqrt{v}}\right) + p_{\text{ext}}\!\left(\frac{c + y}{\sqrt{v}}\right) \le p_{\text{ext}}(T - x) + p_{\text{ext}}(T + x), \qquad x = \frac{|y|}{\sqrt{v}} \in [0, H].$$

On $x \in [0, b - T]$, both arguments lie in $[a, b]$, so $p_{\text{ext}}(T \pm x) = P15.p(T \pm x)$. On $x \in [b - T, H]$, we have $T + x \ge b$ and

$$p_{\text{ext}}(T + x) = P15.p(b)\, e^{-k(T + x - b)}, \qquad k = 4.32544 = \frac{13517}{3125}.$$

Since $u := k(T + x - b) \ge 0$, every term of the exponential power series is nonnegative, so $D_{14}(u) := \sum_{j=0}^{14} u^j / j!$ satisfies $1 \le D_{14}(u) \le e^u$ (in Mathlib: `Real.sum_le_exp_of_nonneg`). With $P15.p(b) > 0$, it follows that $p_{\text{ext}}(T + x) \le P15.p(b) / D_{14}(u)$. Clearing the positive denominator $D_{14}(u)$ reduces the switch inequality on $[b - T, H]$ to the pure polynomial positivity condition:

$$Q_2(x) := D_{14}\big(k(T + x - b)\big)\!\left(\beta + \left(1 - \frac{\beta}{v}\right) h_0\!\left(\frac{v x^2}{L}\right) - P15.p(T - x)\right) - P15.p(b) > 0.$$

With $T = 5.4391798794$ and $\beta = 0.0000394513094$, both $Q_1(x) > 0$ on $[0, b - T]$ and $Q_2(x) > 0$ on $[b - T, H]$ are certified in exact rational Bernstein arithmetic (19 total leaves), and $T^2 v \le C^2 \gamma$ holds with exact positive margin for $C = 2.698619032$.

### Lean 4 Patch Sketch (`Spencer/Legendre/Switch.lean`)

In `Barrier.comparison`, replace `min b (T + |y|/√v)` with `T + |y|/√v`:
- `hr : m.a ≤ T + |y|/√v := by linarith only [hl, hx.1]`
- `h₂ : T + |y|/√v ≤ (c + |y|)/√v := by rw [add_div]; exact add_le_add hT le_rfl`
And in `Compact.on_compact`, split on `x ≤ b - T` (using `Base.extend_p`) vs `b - T < x` (using `Base.extend`, `Base.outside`, and `Real.sum_le_exp_of_nonneg` for $D_{14}$). All remaining modules (`A269956`, `P15`, `Compact`, `Finish`) are unchanged.

## Verification

Run the standalone zero-float Python stdlib verifier:

```bash
python3 -B verify_c10c_ub.py
```

Checks performed (total runtime ~1.9s):
1. Self-AST zero-float audit (0 float literals, 0 `float()` calls).
2. SHA-256 verification of pinned `data/P15Data.lean` (`b444fab4...`) and `data/A269956Data.lean` (`9bc587ad...`).
3. Exact rational verification of all premises of `Legendre.square_of_early` and `T^2 * v <= C^2 * gamma`.
4. Exact rational adaptive Bernstein certification of $Q_1 > 0$ on $[0, b - T]$ (1 leaf) and $Q_2 > 0$ on $[b - T, H]$ (18 leaves).
5. 7/7 planted-error negative controls (`NC1_T_too_small`, `NC2_beta_too_small`, `NC3_beta_too_large`, `NC4_C_too_small`, `NC5_T_exceeds_b`, `NC6_wrong_k_constant`, `NC7_tampered_P15_bytes`) all rejected.

## Lower Bound Side Note

We also audited the lower bound side (`5/sqrt(8) ~ 1.767766953`, `[H2026]`) for $n \ge 13$:
- Exhaustive search over all circulant sign matrices for $n = 15..20$ found no covering code beating $5/\sqrt{8}$ (closest: $n=15, R=4$ missed 31 of 1096 orbits).
- Simulated annealing for antipodal covering codes at $(n=15, R=4, M=15)$, $(n=18, R=5, M=20)$, and $(n=20, R=6, M=20)$ did not reach 0 uncovered vertices.

## Attribution

Inherits the proof architecture, early descent (`A269956`), and compact terminal dual (`P15`) of Evan Sinclair Smith (`evnsnclr/spencer-10c-palomar`, Apache 2.0; see `data/LICENSE` and `data/NOTICE`).
