# Romanoff's Constant Upper Bound (v2): C_45a < 0.489241

Pure Python standard-library zero-float exact rational certificate establishing:

`C_45a <= 0.489240996195... < 489241 / 1000000 = 0.489241`

## Comparison vs Prior Records

| Reference | Upper Bound | Margin (ours below ref) |
| --- | --- | --- |
| `[S2026c]` (Salavatov) | `141020067608644857 / 2^58 = 0.489261643729...` | `>= 2.0647533e-5` |
| `[NW2026-45a]` (Wright) | `0.489260965*` | `>= 1.9968e-5` |
| `[Tir2026-45a]` (Tiruviluamala) | `0.4892559*` | `>= 1.4903e-5` |
| `[NW2026-45ab]` (Wright) | `0.489253455114*` | `>= 1.2458918e-5` |
| **This work (`C_45a_v2`)** | **`0.489240996195... < 0.489241`** | **New record** |

## Mathematical Method

Starting from Salavatov's pinned `[S2026c]` mod-4 surrogate (`vec_400.txt`,
`atoms_rest400_17.txt.gz`, `kappa.txt`, `result.json`, commit
`bd9add2d05a32980e1ed085638e56b77d14b97b8`), consider event `E` of probability
`(2/3)(2/5) = 4/15` on which base primes `3` and `5` leave one surviving
residue class modulo `4`.

We refine 7 pairwise-disjoint units `U_1, ..., U_7` from `vec_400.txt` in
Smith-rule order via a telescoping conditional-Jensen martingale `Z_0 -> Z_1 -> ... -> Z_7`:

1. `frac673` (prime `673`, mod `48`, `m = 12`): `corr >= 3.375515e-6`
2. `frac331` (prime `331`, full mod `60`, `m = 15`, exploiting both mod-3 and mod-5 base contrast): `corr >= 7.441994e-6`
3. `group193-433-641` (single-prime-active events `193` mod `48`, `433` mod `24`, `641` mod `16`): `corr >= 6.839405e-6`
4. `group577-1153-5153` (`577` mod `48`, `1153` mod `48`, `5153` mod `16`): `corr >= 7.05437e-7`
5. `group67-199-353` (`67` mod `12`, `199` mod `12`): `corr >= 1.894569e-6`
6. `group103-307-409` (`103, 307, 409` mod `12`): `corr >= 2.78479e-7`
7. `group79-131-313` (`79, 313` mod `12`): `corr >= 1.12133e-7`

At step `i`, `Z_{i-1} = E[Z_i | F_{i-1}]` and `f(x) = min(1/2, x)` is concave, so
restricting `E[f(Z_{i-1}) - f(Z_i)]` to the `F_{i-1}`-measurable event
`E ∩ I_1 ∩ ... ∩ I_{i-1}` (where `I_j = {U_j = 1 on the surviving mod-4 class}`)
and to disjoint single-prime-active events inside `U_i` strictly lower-bounds
the true reduction. On `I_1 ∩ ... ∩ I_{i-1}`, `U_1, ..., U_{i-1}` act identically
as `1`, while `U_{i+1}, ..., U_7` and the remaining 393 units in `vec_400.txt`
act via their exact mod-4 scalar laws. For each `(m, d4)` profile, the pointwise
Jensen gap `g(u)` is quasiconcave, so its exact minimum on `[u_lo, u_hi]` equals
`min(g(u_lo), g(u_hi)) >= 0`.

## Verification

Run offline with Python 3.10+ (zero external dependencies, ~17s):

```bash
python3 -W error verify_c45a_v2.py
```

Checks performed:
- `0` AST float literals, `0` float calls, `0` numeric `/` divisions, `0` `assert` statements, `0` float/math imports.
- SHA-256 verification of all 4 pinned `[S2026c]` files.
- Exact rational reconstruction and mean/probability check of all 400 units in `vec_400.txt`.
- Primality, disjointness, and exact inactive-mass cross-check (`lookup[1] == prod (q - d4)/q`) for all 7 refined units.
- Exact integer outward-rounded interval arithmetic at `G = 65536`, `COARSE_STEP = 128`, scale `S = 2^64`.
- `7/7` planted-error negative controls rejected.

## SHA-256 Digests

- `verify_c45a_v2.py`: `38a35edcde7993b084ae53741d892129d1507be9dee2acbed920074c391cf6af`
- `certificate_c45a_v2.json`: `fcbc3e02f34f0732ec90dee74f1044881b2e526e846a6184a1c2d5aa792efc1c`
- `data/atoms_rest400_17.txt.gz`: `a44bb1b2ec66a8c31f786aa813877d2ccb382231e86cac88125712b1820ee9d4`
- `data/kappa.txt`: `9ba9eb355870864d8a320e5a33979a84bd8eeec93cdffbc6a03f71e901f4b7c1`
- `data/result.json`: `86e15d4823e0f56e5b96d37da50f5f8eeb858c029b76085531c5a1990482a093`
- `data/vec_400.txt`: `752ff8bbb26caa77143e98f58026f4f03bbd738481d31916ba03522ceb20a346`
