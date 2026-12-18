# C_49a Lower Bound (v3): Erdos-Szemeredi 3-Sunflower-Free Capacity

## Claim

For the Erdos-Szemeredi 3-sunflower-free capacity (constant `49a` of `teorth/optimizationproblems`),

    C_49a = lim_{n -> infinity} f(n)^(1/n) > 1571689807218387522 / 10^18 = 1.571689807218387522.

The 21-state, 15-bit finite-state automaton in `automaton.txt` has Perron root enclosed in

    882068981490967098210187 / 10^21 <= rho(M) <= 882068981490967104256842 / 10^21
    1.571689807218387522 < rho(M)^(1/15) < 1.571689807218387524,

which strictly improves upon all live and open-PR bounds:
- PR `#1135` (15-state automaton, `1.571689079515775735`, upper endpoint `1.571689079515775736`): gain `+7.27702611786e-7` (approximately 2.0x PR `#1135`'s entire 7-state extension gain of `+3.648e-7` over its 8-state core).
- PR `#1127` (`[GuptaC492026b]`, 10-state automaton, `1.571642688886500504*`): gain `+4.71183318870e-5`.
- `C_49a_v2` (28-state automaton, `1.571635340513521`): gain `+5.44667048740e-5`.
- Live `constants/49a.md` (`[NW2026-49a]`, 10-state automaton, `1.571635112267*`): gain `+5.46949513875e-5`.
- `[DuC492026b]` (`1.571634061627*`): gain `+5.57455917605e-5`.
- `[KirC492026b]` (`1.57162506806634606505*`): gain `+6.47391520415e-5`.

## Method and Construction

Building on the 15-bit Kirschenman-Du walk lemma and the 15-state automaton of PR `#1135`, we combine two mathematical optimization techniques:

1. **Collatz-Wielandt Constrained Joint MILP Large-Neighborhood Search (CW-MILP LNS)**:
   In each round we select a focused target row or column of the transition matrix `M` and construct a deduplicated 0-1 MILP jointly over candidate word insertions, droppable existing entries, and all unordered state-triple relation variables `r_s` (fixing non-neighborhood old entries to `1` to compress the constraint matrix while preserving exact global soundness). Crucially, we add explicit per-row Collatz-Wielandt Perron-Frobenius constraints `(M_new v_old)_i >= (1 - slack_i) * rho_old * v_old[i]` (with `slack_i = 0` on `{0, 1}`) alongside a Hamming drop cap, eliminating the linearization overshoot that otherwise degrades `rho(M)` when large multi-word exchanges alter the eigenvector. After each accepted round, we discard the solver's proposed relation and recompute the exact minimal reachable closure `R`. Three full row/column sweeps on the 15-state graph alone raised `rho(M)` from `882.0628554556` to `882.0685756248` (`rate = 1.571689759006295`, a `+6.795e-7` gain on the same 15 states while reducing the edge count from 102 to 90; notably, incoming transitions into state 8 grew from `37/74/23` to `112/184/65` from states `0/1/3`).
2. **Parallel Bitset State Expansion + Post-Expansion CW-MILP Sweeps**:
   Using a 10-thread C++20 bitset searcher with hybrid group selection (combining top incoming/outgoing triple masks by eigenvector weight, weight-to-popcount ratio, and minimum popcount), we adjoined 6 new states (`15..20`, raising the rate to `1.571689799306566`) and followed with two full 21-state CW-MILP sweeps to reach `rho(M) = 882.068981490967...` (`rate > 1.571689807218387522`).

The final automaton has:
- `21` states (`0..20`), primitive with `K0 = 3` (`min(M^3 finish) = 90`, `min((M^T)^3 start) = 795`)
- `2,838` minimal reachable, symmetric allowed ordered state triples in `R`
- `146` non-empty edges
- `7,292` total 15-bit edge words

## Exact Verification

Run the standalone, pure-stdlib, zero-float Python 3 verifier:

```bash
python3 -W error verify_c49a_v3.py
```

The verifier (`verify_c49a_v3.py`, AST-audited: `0` float literals, `0` true-division `/` operators, `0` `float`/`math`/`Decimal` imports or calls, `0` `assert` statements) checks:
1. All hypotheses `(H1)-(H3)` of the Kirschenman-Du walk lemma on `automaton.txt`, exhaustively verifying all `134,557` unordered triples of non-empty edges with allowed source triples via flat-array binary tries with a sound 15-bit AND/OR bounding-box prefilter (`0` violations).
2. The exact integer Perron sub-eigenvector certificate in `certificate.json` against the transition matrix `M` recomputed directly from `automaton.txt`:
   - `P * v[i] <= Q * (M v)[i]` for all `i in 0..20` (`P = 882068981490967098210187`, `Q = 10^21`)
   - `0 < v[i] <= D * (M^K0 finish)[i]` for all `i in 0..20` (`K0 = 3`, `D = 608284271226495`, `finish = [1, 1, 0, ..., 0]`)
   - `1571689807218387522^15 * Q < P * (10^18)^15`
   - Strict gain over `[NW2026-49a]`, `C_49a_v2`, PR `#1127`, and PR `#1135` (including PR `#1135`'s upper endpoint `1571689079515775736 / 10^18`).
3. `8/8` planted adversarial negative controls (forbidden end triple, broken symmetry, missing diagonal, dropped reachable triple, planted same-edge sunflower, pure cross-edge same-destination collision on fresh 1-word edge `(6, 0)`, inflated `bound_num`, inflated `P_num`), all rejected.

Runtime: `10196 ms` (~10.2 s) with zero warnings under `python3 -W error`.

## Files and Checksums (SHA-256)

- `automaton.txt` (`64,147` bytes): `10a23b7880a8375a2c594ce02b30414b04b961a87f08a1a7e8985060490c257c`
- `certificate.json` (`809` bytes): `2297d57c52af9a68a5464d1eae91652753796f10360a408c00ed9345fc4afaca`
- `verify_c49a_v3.py` (`15,988` bytes): `a223aa42d42e1714091093e8bf0d238647ff9f452d627c9dde9fe9272e1a4376`
- `README.md`: this file
