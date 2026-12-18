# C_9a v2: Shannon Capacity of the 7-Cycle (Lower Bound)

## Certified Bound

$$\Theta(C_7) > \frac{8147123520287559}{2500000000000000} = 3.2588494081150236$$

### Comparisons

- Live record in `constants/9a.md` (`[AH2026C7b]`): `3.258840854198368095938177042064`
  - Exact gain: `+534619790969003863934871 / 62500000000000000000000000000` (`+8.553916655504e-06`)
- Open PR #1088 (`d3lefts` / NIGHTFALL): `3.258849407268554`
  - Exact gain: `+1058087 / 1250000000000000` (`+8.464696e-10`)
- Open PR #1101 (`C_9a` v1 / `[Tir2026-9a]`): `3.258849407268566138`
  - Exact gain: `+423228731 / 500000000000000000` (`+8.46457462e-10`)

## Mathematical Construction

The proof refines the length-300 marked product construction, joint filling frames, and anchor linear program of Mira (building on Polak-Schrijver, Itty-Rosin-Carstensen-Reichman, Gao, Buys-Polak-Zuiddam, Tandon, Inan, LVfa, LaVerdi, and Sparks X002) through four independent structural improvements:

1. **Parity-lifted length-4 frame batch code (`BATCH_WORDS[4]`)**:
   In the 11-letter frame alphabet `BNADHVZWFXY` with separation graph `BATCH_EDGES`, the base 5-coordinate factor `Z` (cardinality 322, odd-only parity count $q = 2$) carries strictly higher marginal anchor value than `N` (cardinality 322, $q = 0$) because every anchor width $k \in \{1,\dots,9\}$ satisfies $c_{k,Q}/c_{k,P} \in [1.026, 1.043]$. Replacing four words of the 29-word length-4 batch code:
   - `NVAB -> ZVAB`
   - `NVNA -> ZVNA`
   - `HADH -> VADH`
   - `VVNV -> HVZV`
   preserves exact pairwise separation across all $\binom{29}{2}$ word pairs under `BATCH_EDGES` and contributes `+7.44e-10` to the certified rate.

2. **Improved binary join-tree topologies for widths 7 and 9**:
   Every binary tree over the base 5-coordinate frame `a` and its `BATCH_FLIP` image `b` joined via `BATCH_RULE` yields a valid $5k$-coordinate frame satisfying `BATCH_EDGES`. Replacing the width-7 frame `join(t6, b)` with `t7 = join(t5, ba)` and the width-9 frame `join(t6, join(ba, a))` with `t9 = join(t7, ba)` (where `ba = join(b, a)`) strictly increases the parity-weighted mass of the 35- and 45-coordinate frames, contributing `+1.19e-10` to the certified rate.

3. **Upgraded left anchor batch support**:
   Column generation over all length-2, length-3, and length-4 anchor batches identifies `[3, 9, 1, 9]` as a strictly improving basis replacement for `[9, 4, 9]` in `layout_v2.json["left"]`, contributing `+3.8e-12` to the certified rate.

4. **Parity-weighted side-book upgrades and exact rational retuning**:
   All 821 verified parity-weighted slot upgrades across side books of widths 7, 8, and 9 (`side_patch.json`) are retained, and the anchor prices (`prices`) and left-batch weights (`left`) are retuned in 80-digit arithmetic and rounded to exact rationals over `denominator = 10^42`, certifying a strictly positive exact unmarked surplus of `25109663315419289294403460534322` (in $10^{-45}$ units) at `3.2588494081150236`.

## Verification

Run the standalone zero-float, zero-assert, pure-stdlib Python 3 verifier:

```bash
python3 -W error verify_c9a_v2.py
```

Runtime: ~7.2s on Apple Silicon. Checks performed:
- AST self-check confirming zero float literals, zero `float` references, and zero `assert` statements.
- SHA-256 verification of all 5 pinned upstream data files (`data/`) and `mira_sides.json`, `side_patch.json`, and `layout_v2.json`.
- Exact reproduction of the Sparks X002 360-digit reference cardinality `M`.
- Full independent-set verification of all 217 5-coordinate factors in $C_7^{\boxtimes 5}$ and full 10-coordinate exchange fiber verification (`check_ten`).
- Full pairwise separation verification of all 7 side books (widths 3 through 9) after applying `side_patch.json`.
- Full verification of `BATCH_RULE`, `BATCH_EDGES`, `BATCH_FLIP`, the upgraded `BATCH_WORDS[4]`, and the `t7`/`t9` join trees.
- Full 300-coordinate marked block separation and exact `Fraction` anchor/batch inequality check (`surplus > 0`).
- 8/8 planted-error negative controls (adjacent 5D point, conflicting 10D fiber, colliding side-book row, conflicting `BATCH_WORDS[4]` mutation, duplicate `BATCH_WORDS[2]` word, duplicate terminal row, inflated rate `3.258849408115024`, tampered anchor price).

## Files and SHA-256 Digests

- `verify_c9a_v2.py`: `3bf59186d05a673a77b8f9530e0aec08e5d9ad252c4b39c2f8d633d9acd6ce30`
- `layout_v2.json`: `c022619ffaeb5963fd3ebe3a9f619ee976868bf1432d8bbeb3c9a5c4edcad667`
- `side_patch.json`: `9b1354147e6bfff86a81f0ce3651dd06c7651f79125fab147e5788b4203ecedc`
- `mira_sides.json`: `39e6fe7d71f208f5716c07d3b31298fd749ad8ab2e65a18b0d6323b2d77fc1d1`
- `data/`: pinned upstream Sparks X002 / LVfa / BPZ files (`bpz_seed.json`, `rules.json`, `exchanges.txt`, `rectangles.json.gz`, `certificate.json`).
