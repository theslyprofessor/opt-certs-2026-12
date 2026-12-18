# Erdos Minimum Overlap Constant (`C_1b`): Strict Lower Bound `C_1b > 0.38068352`

## Main Result

We establish the strict global lower bound

$$C_{1b} = \inf_{\substack{f: [-1,1] \to [0,1] \\ \int_{-1}^1 f = 1}} \sup_{x \in [-2,2]} \int_{-1}^1 f(t)(1 - f(x+t))\,dt > \frac{38068352}{10^8} = 0.38068352.$$

This strictly improves upon:
- `[NW2026L2]` (`0.38068316600012*`, live `teorth/optimizationproblems` record) by `+3.5399988e-7`, using `25,891` disjoint closed leaves versus `65,191` leaves.
- Open PR `#1141` (`0.380683413`) by `+1.07e-7`.
- `[Sam2026m]` (`0.380683*`) by `+5.20e-7`.
- `[NW2026L]` (`0.38068235*`) by `+1.17e-6`.
- `[Astra2026]` (`0.380681`) by `+2.52e-6`.

## Mathematical Framework and Proof Outline

The proof builds directly on the continuous Fourier reduction of `[Astra2026]` (`iis:2612.01406`) and the charged cellwise odd-part lift and retargeted secant framework of `[NW2026L]` and `[Sam2026m]`:

1. **Preliminary branches and common odd-part budget (`C_BUDGET = 380685 / 10^6`).**
   The verbatim `[Astra2026]` baseline `certificate.json` (decompressed SHA-256 `0cc231103e142224fcc872836416ac4785a7912ec5294ff41f91067dc210b8d4`, strictly integer-valued at scale $D = 10^{15}$) closes all five outer branches (`odd1`, `odd2`, `V3`, `low`, `high`) strictly above `0.380685` and establishes the common odd-part budget `pre` at $\varepsilon = 77 \times 10^{-6}$ with positive exact margin $\ge 8.3225 \times 10^{-8}$ at `0.380685`.

2. **New exact rational Fourier guard rows (`24` new `c1bv2_g*` rows + `97` upstream rows = `121` total).**
   Inside the central six-frequency Fourier box $T = (3.14, 25, 30, 27.5, 23, 35.75)$, we synthesize new exact integer guard rows (`d = 1200`, $n = 12000$, scale $D = 10^{15}$) via high-resolution (`n_grid = 2400`) interior-point linear programming anchored on Cauchy-active wave frequencies, paired with iteratively reweighted ridge regression (IRLS) to construct exact integer Cauchy comparison matrices $B$ achieving zero or near-zero cellwise lift cost $M$ charged at `C_BUDGET = 0.380685`. Redundant non-grid rows are greedily pruned down to `121` required rows (`97` upstream + `24` new `c1bv2_g*`).

3. **Exact raw-integer replay with adaptive sound quadrature.**
   For every one of the `121` guard rows, `verify_c1b_v2.py` computes the exact rational triple `(a, b, M)` directly from raw integers (without trusting any stored `a`, `b`, or `cost` values):
   - Binary fixed-point trigonometric tables at `BASE = 2^60` with 12-term Taylor initialization (degrees 22 and 23), proved truncation bound $u^{23}/23! < 2^{-60}$ for $u = t/n \le 1/2$, and proved recurrence error $20n / 2^{60} \le \mathrm{ERR} = 10^{-12}$.
   - Adaptive sound quadrature mesh `eval_n` (divisible by `d`, with `eval_n <= 12000`), using exact coarsened cellwise lower bounds on $g_0$ when `eval_n < 12000`, and `refined_n = 24000` scalar quadrature where needed (`6` rows total).
   - Sound stride-$s$ Taylor upper bounds $(s/n)^2 / 8 \cdot \sum |c_k| f_k^2$ in `check_cauchy_with_lift`, automatically refining down to `stride = 1` whenever tighter lift control is needed.

4. **Complete 6D domain coverage (zero open pieces, volume = 1).**
   Using the freshly computed exact rational `(a, b, M)` triples at $C = 38068352 / 10^8$:
   - All `55,395` direct boxes of the `56,700`-box clipped Fourier grid satisfy their exact rational inequalities strictly.
   - The exact complement (`1,305` remaining boxes) is partitioned by exact axis-aligned binary split trees (`cover_trees_v2.json.gz`) into `25,891` leaf boxes. Structural induction ($l_j < \mathrm{mid} < h_j$ at every internal node) guarantees subset containment and pairwise interior-disjointness, exact integer volume summation confirms volume conservation `1` (`0` open pieces), and every leaf satisfies $a - C b - M + \mathrm{gain}/D^3 > 0$ in exact rational arithmetic.

## Verification

Requirements: Python 3.10+ standard library only (zero third-party dependencies, zero float literals or `float()` calls in AST, zero `assert` statements).

```bash
python3 -W error verify_c1b_v2.py
```

Expected output (runtime `< 20s` on a multi-core CPU):
- `VERIFIED STRICT LOWER BOUND: C_1b > 0.38068352`
- `Guard rows replayed from raw integers: 121 (97 upstream + 24 new c1bv2_g*)`
- `Global 6D Fourier grid: 55395 direct + 1305 refined -> 25891 disjoint closed leaves (0 open pieces, volume = 1)`
- `Planted-error negative controls: 6/6 PASS`

## Planted-Error Negative Controls

`verify_c1b_v2.py` executes 6 negative controls on every run and requires all 6 to raise `ValueError`:
1. `NC1`: Inflate target by `+10^-4` -> rejected by grid/leaf inequality check.
2. `NC2`: Corrupt a binary split midpoint outside its parent interval -> rejected by split validity check.
3. `NC3`: Replace a split subtree with an invalid leaf row (`low`) -> rejected by leaf inequality check.
4. `NC4`: Mutate raw integer `abcd[1]` to `+1` (violating $c \le 0$) -> rejected by `evaluate()`.
5. `NC5`: Corrupt Cauchy comparison matrix entry `B[0][0]` by `+10^18` -> rejected by Cauchy total/lift check.
6. `NC6`: Corrupt subadditivity weight `sub[0][2]` to `-1` -> rejected by nonnegativity check.

## Artifact Manifest (1.57 MB total)

| File | Size | SHA-256 |
| ---- | ---- | ------- |
| `certificate.json.gz` | 255 KB | `36554332b67ddcfec8a0de5157cddd74b0a537f9e1a7e57d19903fc93e4b3c3f` |
| `guard_rows_v2.json.gz` | 972 KB | `087e08e73e3eb2292cdaf6420f2ea3f5174fa6c170891dc056fd5db0a3c620d2` |
| `grid_v2.json.gz` | 276 KB | `129418db5b64b5c48867057b55e2a9d79364824cacb5dede52c6dd64bead5ffa` |
| `cover_trees_v2.json.gz` | 65 KB | `78e6b142c73794b65def5984dcfa6d094648413050b07973fe0b1e8fd656388a` |
| `verify_c1b_v2.py` | 31 KB | `5e507b708b0c08747d8ef3123d3d141aeb4751eca61169d75fca8326ba71e7ec` |

## Attribution

Builds directly on `[Astra2026]` (continuous Fourier reduction and baseline `certificate.json`), `[NW2026L]` (cellwise odd-part lift and retargeted secant grid), and `[Sam2026m]` (upstream `jpsamar_g*` guard rows).
