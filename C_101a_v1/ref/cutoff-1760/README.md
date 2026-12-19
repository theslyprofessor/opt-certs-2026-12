# A uniform cutoff of 1,760 for the Erdős–Gyárfás balanced colouring conjecture

Rob Sneiderman · 15 December 2026

For every integer $r \ge 1760$, every colouring of the edges of $K_{r^2+1}$ from a palette of $r$ colours admits $r+1$ vertices spanning at most $r-1$ colours. This gives an upper bound on the least uniform cutoff in [101a](https://github.com/teorth/optimizationproblems/blob/main/constants/101a.md). Whether the least cutoff is 3 remains open.

This proof adapts Robert F. Tilley Jr.’s [1,900 proof and Lean sources](https://doi.org/10.5281/zenodo.25251931) (G-14, Inc., version 1.0). See the [argument](Argument.md) and [source attribution](NOTICE.md).

## What Lean checks

- [Independent.all_large](proof/Statement.lean) quantifies over all maps from increasing pairs of distinct vertices in `Fin (r^2+1)` to `Fin r`. The selected vertices form a duplicate-free list of length $r+1$. Counting the labels seen on its increasing pairs gives at most $r-1$.
- [Check101a.cutoff](proof/LowTry1760Match.lean) proves that a least admissible threshold $m\ge3$ exists and satisfies $m\le1760$. The proof uses Lean core and expresses the finite sets by lists.
- [Balanced.cutoff1760](proof/LowTry1760Closed.lean) combines the structural argument, the three-row estimates and the [rank schedule](proof/LowTry1760Schedule.lean). The rational witnesses are in the Lean files. The proof requires no search and reads no tables at build time.

## Reproduce the verification

Use [Lean 4.32.0](https://github.com/leanprover/lean4/releases/tag/v4.32.0) (commit `8c9756b28d64dab099da31a4c09229a9e6a2ef35`), including `leanchecker`, and Python 3.10 or later. Run from the extracted directory. With elan, install the version in [lean-toolchain](lean-toolchain) first.

```sh
sha256sum -c --quiet SHA256SUMS
python3 -IBS check_schedule.py
python3 -IBS replay.py ../run-1760
```

On macOS the first command can be replaced with `shasum -a 256 -c SHA256SUMS`. The optional schedule check compares the TSV data and recurrence with the Lean literals. Lean itself verifies the row inequalities. The runner checks [the source manifest](sources.sha256), starts with an empty temporary directory, builds the 512 imported modules and the statement with warnings treated as errors, checks ten axiom reports and runs `leanchecker --verbose --fresh Statement`. The temporary build is discarded on exit. Choose a new output directory for each run. Use `--jobs 1` to reduce peak build memory.

## Verification record

The [Linux log](evidence/linux.log) and [receipt](evidence/receipt.json) record a clean, network-disabled, author-side run on Linux AArch64. All ten reported declarations use only `propext`, `Classical.choice` and `Quot.sound`. The final replay checks the statement and imported declarations in a fresh environment using Lean's own kernel. No external kernel or third-party review is claimed. [Object hashes](evidence/objects.sha256) identify this run and can vary between environments.
