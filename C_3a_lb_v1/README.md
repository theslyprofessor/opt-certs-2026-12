# New Lower Bound for $C_{3a}$: $C_{3a} > 1.214181425095974291494$

## Result

The Gyarmati-Hennecart-Ruzsa sum-difference constant $C_{3a}$ is the supremum of exponents $c$ such that there exist arbitrarily large finite sets $A, B \subset \mathbb{Z}$ with $|A + B| \ll |A|$ and $|A - B| \gg |A + B|^c$.

We certify an explicit finite GHR seed $V \subset \mathbb{Z}_{\ge 0}$ ($0 \in V$, $|V - V| < 2\max(V) + 1$) achieving
$$C_{3a} > \frac{1214181425095974291494}{10^{21}} = 1.214181425095974291494.$$

### Exact Comparison vs Live `constants/3a.md`

| Entry | Bound | Improvement by this certificate |
| ----- | ----- | ------------------------------- |
| Live `[O2026]` (Lean-formalized) | `1.21418` | `+1.425095974291494 x 10^-6` |
| Live `[Pin2026b]` (untruncated) | `1.21418142509597371019...` | `+5.8130 x 10^-16` |
| Live `[Tir2026-3a]` | `1.21418142509597427*` | `+2.1494 x 10^-17` |
| Live `[See2026-3ae]` (exact `1545116727794664022 / 1272558363897332011`) | `1.214181425095974291357341...*` | **`+1.366585 x 10^-19`** |
| **This certificate (`C_3a_lb_v1`)** | **`1.214181425095974291494`** | **New record** |

## Construction: Extended-Cutoff Semigroup-Aligned 2nd-Level Nested Projection

1. **Base semigroup alphabet:** Let $U = 250$ and $S_0 = \langle 4, 5 \rangle \cap [0, 250] = [0, 250] \setminus \{1, 2, 3, 6, 7, 11\}$ ($|S_0| = 245$, $0 \in S_0$). Extending the cutoff from $U = 220$ to $U = 250$ captures additional positive tail mass in both $S_1$ and $D_1$ (`|D1| = 66531`, `|S1| = 65673`).
2. **1st-level 2-variable projection ($M_1$):** With $(a_1, b_1) = (71, 72)$ and integer weights $(w_1, w_2) = (16081466450610438, 16088727277398987)$,
   $$M_1 = \{ 71 s + 72 t : s, t \in S_0 \} \subset [0, 35750], \qquad c_1(x) = \min \{ w_1 s + w_2 t : s, t \in S_0,\; 71 s + 72 t = x \}.$$
3. **2nd-level semigroup-aligned projection ($M_2$):** Choose coprime $(A, B) = (13963, 13968)$, where $B = 72 \cdot 194$ and $A = 71 \cdot 5 + 72 \cdot 189 = B - 5$. Set
   $$M_2 = \{ 13963 x + 13968 y : x, y \in M_1 \} \subset [0, B_2], \qquad B_2 = 998{,}533{,}250,$$
   with $c_2(m) = \min \{ c_1(x) + c_1(y) : x, y \in M_1,\; A x + B y = m \}$.
4. **Finite-$N$ cost-bounded vector set and Bertrand cyclic compression:**
   With $\Theta = 1214181425095974291494 / 10^{21}$, $R = 1/(2 - \Theta) = 500000000000000000000 / 392909287452012854253$, $\tau = 10^{-17}$, $\tau_D = R\tau$, and $N = 10^{35}$:
   - Exact one-directional dropped sum set $L_S^+$ (keeping the unique minimum-cost representative with smallest $u$ per equivalence class, including ties $c_1(u - B) + c_1(v + A) \le c_1(u) + c_1(v)$) gives a rigorous upper bound $Z_{S2}^{\text{hi}}$.
   - Exact pairwise-minimum union bound across all $k = 1 \dots 5$ difference layers gives a rigorous lower bound $Z_{D2}^{\text{lo}}$.
   - Finite-$N$ Robbins-Stirling + floor-shortfall + $d = 0$ excess bound gives per-label penalty $\le \ln 3 + \frac{3}{2}\ln N + Z_{D1}^2$ (verified $N \ge 3$ and $N / Z_{D1}^2 \ge K$).
   - Bertrand's postulate yields a prime $p \in (|\mathcal{D}_N| + 2 B_2 + 1,\; 4|\mathcal{D}_N|)$ and a linear compression $\phi_{w^*}: \mathbb{Z}^N \to \mathbb{Z}/p\mathbb{Z}$ whose canonical lift $U \subseteq \{0, \dots, p-1\}$ and dilation $V = 2U$ satisfy $0 \in V$, $|V - V| < 2\max(V) + 1$, and $C_{3a} > \Theta$.

## Verification and Checksums

Run the standalone, pure-stdlib, zero-float, zero-assert Python 3 verifier:

```bash
python3 -W error verify_c3a_lb_v1.py
```

Observed results (`1.774s` total runtime, exit code `0`, zero warnings):
- AST self-audit: `float_consts=0, float_calls=0, true_divs=0, asserts=0`
- Exact cross-multiplication vs `[See2026-3ae]`: `Strictly > [See2026] : True`
- Per-coordinate margin: $\Delta_{\text{lo}} = \ln Z_{D2}^{\text{lo}} - R \ln Z_{S2}^{\text{hi}} > +6.310514 \times 10^{-21}$
- Main term: $N \Delta_{\text{lo}} > 631{,}051{,}422{,}898{,}035$
- Finite-$N$ Stirling + shortfall penalty upper bound: $< 3{,}812{,}849{,}428{,}463$
- Cyclic-compression penalty upper bound: $< 3$
- Net log margin: $> 627{,}238{,}573{,}469{,}570 > 0$
- Planted negative controls rejected: **8/8** (overclaimed $\Theta = 1.214181425095974291495$, non-coprime $(13964, 13968)$, too-small $N = 10^{30}$, corrupted semigroup, PR #1066 scale $(14035, 14036)$, unprojected $M_1$ ceiling, missing $0$ in $S_0$, and truncated cutoff $U = 200$).

### SHA-256 Checksums

- `cert_c3a_lb_v1.json`: `4a89ad6c20530c35c9f4a991f99ec073cfbe93a4b49f2809f37a79d3fd3ed22e`
- `verify_c3a_lb_v1.py`: `6b0fef578c7648323d37572ff7fb9c33d47ab8194b54f05932a6a838417dcc2a`
