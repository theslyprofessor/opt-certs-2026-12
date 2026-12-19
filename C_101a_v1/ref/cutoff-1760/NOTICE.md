# Attribution and changes

Rob Sneiderman, 15 December 2026

This package adapts the proof and Lean formalization of **Robert F. Tilley Jr., G-14, Inc.**, [*A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture*](https://doi.org/10.5281/zenodo.25251931), **version 1.0**, 15 December 2026. His [ORCID](https://orcid.org/0009-0001-1910-0760) and version DOI identify the original work.

The original paper, explanatory material and tables are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The original Lean sources and build instructions are available under [Apache 2.0](LICENSE-APACHE-2.0.txt). The original [rights and attribution notice](RIGHTS.md) is included verbatim. Tilley’s paper gives the history and references for the earlier arguments.

## Source provenance

- Archive from the version DOI above, `Tilley-Erdos617-1900-Lean.zip`, SHA-256 `3b3b568015f327b20d84fe1c91b5e1c3a9946f0f1bd4c68a4ccf2b8644262ae1`.
- Of the 512 modules imported by the statement, 41 retain their original filenames and contents. The 471 modules whose names begin with `Low` include the adapted proof, new lemmas and certificates. Many changes consist of updating imports and numerical bounds. The [argument](Argument.md) identifies the mathematical changes.
- The new covers use Tilley’s plan format. The original template for both `LowNewRankDeck.lean` and `LowHighRankDeck.lean` is `RankDeck.lean`. The latter’s generated header calls that template `RankHighDeck.lean`. The numbered block files use the structure of Tilley’s first block with new inputs.
- The changes exclude the recipient from pooled senders, condition the second cover on failure of the first test, and evaluate the two error terms at common endpoints. The tables contain newly computed parameters. The ordered-edge statement, minimum-cutoff proof, replay runner and table comparison are included here.

I used OpenAI Codex for the refinements, parameter search, Lean formalization, checks and writing. The verification log records an author-side run.
