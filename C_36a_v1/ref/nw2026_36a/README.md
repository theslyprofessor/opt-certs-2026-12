# 36a: a tighter pure three-point bound for sphere packing in R^4

**Proposed result:** `Delta_4 <= 0.633175978821*`.
The exact endpoint is
`4455579847307632207155030429/7036874417766400000000000000`.
This improves the exact endpoint of Sonny's tabled [#930] by
`39408384198545145761457758787840753/241785163922925834941235200000000000000` (about 0.0001629892569).
This is a candidate, not newly Lean-certified or outside-reviewed.
This improves the listed pure-three-point benchmark, not the overall state of the art.
We did not assess the stronger self-archived Voronoi/census claims or the
exact-density claims of [Kevin Li](https://hexagonmath.org/2612.02146v2)
and [Manvir Jaswal](https://hexagonmath.org/2612.02584v1).

## Replay

Python 3 with `python-flint==0.9.0` (install in your own environment):

    python3 replay.py

The quick replay downloads two immutable upstream files and checks their
SHA-256 before use. If provided locally, use
`--base /path/to/cert_36a.json --checker /path/to/verify.py`.
Add `--emit cert_36a.json` to save the complete reconstructed certificate.
Add `--full` to recalculate both 3D sign checks (upstream Python replay
originally took ~12 minutes). The quick replay checks all changed
inequalities by two routes, transfers the same 3D inequalities by
exact input comparison, and rejects seven negative controls.

## Certificate argument

Keep the geometry, all non-origin harmonic entries, all-short
triangle inequality and far-opposite triangle inequality fixed, exactly.
Reoptimize the degree-35 radial two-point polynomial in the normalized
Laguerre basis jointly with the origin cross terms using a finite convex
quadratic search with cutting planes and the exact Schur complement bound
on the origin scalar. Then retain a strictly feasible rational witness
with Q(0)=1. The search is not trusted. The exact sign checks certify Fourier positivity
Q(w)>0 and far-tail negativity P(z)<0 over the respective half-lines
by Sturm sequences and independently by shifted polynomials plus
Bernstein subdivision. The 1D pair inequality is checked independently
in the original Laguerre jet coordinates (Arb-256) and as a polynomial
plus an exponential times a polynomial in scaled Chebyshev coordinates
(Arb-192). The 3D sign checks involve only the geometry and annulus
kernel and do not involve the two-point function. Pinning and comparing
these unchanged inputs therefore transfers those inequalities exactly.
Strict positive definiteness and the density objective are checked over
the rationals. The exact gain is not a rounding-only improvement.

## Attribution and evidence status

Uses Sonny's decoupled-origin cyclic truncated three-point kernel,
checker, and analytic transfer to the packing-density bound, as stated in
his [pinned source]. This builds on the truncated three-point bound of
Cohn, de Laat and Salmon and the Cohn–Elkies dual bound. NIGHTFALL used AI
assistance for the numerical search, interval checks and preparation of
the replay. No original upstream implementation is redistributed in this
ZIP. No Lean proof or outside replay of this new witness is
claimed.

[#930]: https://github.com/teorth/optimizationproblems/pull/930
[pinned source]: https://github.com/SonnyChecksIn/sphere-packing-4d-36a/tree/aafe2a2ec47f891d035d542dcc33f89c582ecedb
