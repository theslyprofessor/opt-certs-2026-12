# Romanoff's Constant Upper Bound (v3): C_45a < 0.4892384

Pure Python standard-library zero-float exact rational certificate establishing:

`C_45a <= 0.489238326924... < 4892384 / 10000000 = 0.4892384`

## Comparison vs Prior Records

| Reference | Upper Bound | Margin (ours below ref) |
| --- | --- | --- |
| `[S2026c]` (Salavatov) | `141020067608644857 / 2^58 = 0.489261643729...` | `>= 2.3316804e-5` |
| `[NW2026-45ab]` (Wright) | `0.489253455114*` | `>= 1.5128187e-5` |
| `[Tir2026-45a-v2]` (Tiruviluamala) | `0.489240996195... < 0.489241*` | `>= 2.669269e-6` (`>= 2.673075e-6` below `0.489241`) |
| **This work (`C_45a_v3`)** | **`0.489238326924... < 0.4892384`** | **New record** |

## Mathematical Method

Starting from Salavatov's pinned `[S2026c]` mod-4 surrogate (`vec_400.txt`,
`atoms_rest400_17.txt.gz`, `kappa.txt`, `result.json`, commit
`bd9add2d05a32980e1ed085638e56b77d14b97b8`), consider event `E` of probability
`(2/3)(2/5) = 4/15` on which base primes `3` and `5` leave one surviving
residue class modulo `4`.

We extend `[Tir2026-45a-v2]`'s 7-unit telescoping conditional-Jensen martingale
by adding exact mod-20 (`m = 5`, `bx5`, projected from the exact mod-60 base law
`bx15`) and mod-8 (`m = 2`, `bx2`, projected from `bx12`) phase retention, and
refining 14 pairwise-disjoint units `U_1, ..., U_14` from `vec_400.txt` in
Smith-rule optimal order:

1. `frac673` (`673` mod 48): `corr >= 3.375515e-6`
2. `frac331` (`331` mod 60): `corr >= 7.441994e-6`
3. `group193-433-641` (`193` mod 48, `433` mod 24, `641` mod 16): `corr >= 6.839405e-6`
4. `group101-251-601` (`101, 251, 601` mod 20): `corr >= 3.073171e-6`
5. `group577-1153-5153` (`577, 1153` mod 48, `5153` mod 16): `corr >= 4.67209e-7`
6. `group71-281-337-1801` (`71, 281, 1801` mod 20, `337` mod 12): `corr >= 1.467745e-6`
7. `group67-199-353` (`67, 199` mod 12, `353` mod 8): `corr >= 5.36924e-7`
8. `group1201-8101-100801` (`1201, 100801` mod 60, `8101` mod 20): `corr >= 8.225e-9`
9. `group103-307-409` (`103, 307, 409` mod 12): `corr >= 7.0111e-8`
10. `group79-131-313` (`79, 313` mod 12, `131` mod 20): `corr >= 2.9840e-8`
11. `group181-271-631` (`181, 271, 631` mod 60): `corr >= 5.316e-9`
12. `group211-421-1321` (`211, 421, 1321` mod 60): `corr >= 1.194e-9`
13. `group449-2689-14449` (`449, 2689` mod 16, `14449` mod 12): `corr >= 8.8e-11`
14. `group1009-3361-38737` (`1009, 3361, 38737` mod 24): `corr >= 6.1e-11`

## Verification

Run offline with Python 3.10+ (zero external dependencies, ~15.2s):

```bash
python3 -W error verify_c45a_v3.py /path/to/S2026c/data
```

Checks performed:
- `0` AST float literals, `0` `float()`/`complex()` calls, `0` `assert` statements, `0` float/math imports.
- SHA-256 verification of all 4 pinned `[S2026c]` files.
- Exact rational reconstruction and mean/probability check of all 400 units in `vec_400.txt`.
- Primality, disjointness, and exact inactive-mass cross-check (`lookup[1] == prod (q - d4)/q`) for all 14 refined units.
- Exact integer outward-rounded interval arithmetic at `G = 65536`, `COARSE_STEP = 128`, scale `S = 2^64`.
- `7/7` planted-error negative controls rejected.

## SHA-256 Digests

- `verify_c45a_v3.py`: `82a8a52d16535608539bd8133e757099a71ed8ee70a081fb7465d6ed07088634`
- `certificate_c45a_v3.json`: `813aea59285efc5d818599b91c280e487681c2314ee15780f320bf0718b8fa45`
- `data/atoms_rest400_17.txt.gz`: `a44bb1b2ec66a8c31f786aa813877d2ccb382231e86cac88125712b1820ee9d4`
- `data/kappa.txt`: `9ba9eb355870864d8a320e5a33979a84bd8eeec93cdffbc6a03f71e901f4b7c1`
- `data/result.json`: `86e15d4823e0f56e5b96d37da50f5f8eeb858c029b76085531c5a1990482a093`
- `data/vec_400.txt`: `752ff8bbb26caa77143e98f58026f4f03bbd738481d31916ba03522ceb20a346`
