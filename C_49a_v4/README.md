# C_49a Lower Bound (v4): Erdos-Szemeredi 3-Sunflower-Free Capacity

## Claim

For the Erdos-Szemeredi 3-sunflower-free capacity (constant `49a` of `teorth/optimizationproblems`),

    C_49a = lim_{n -> infinity} f(n)^(1/n) > 1571689857342118635 / 10^18 = 1.571689857342118635.

The 31-state, 15-bit Kirschenman-Du automaton in `automaton.txt` has Perron root certified by an exact 24-digit integer Collatz-Wielandt sub-eigenvector in `certificate.json`:

    rho(M) >= 882069403450167812280718 / 10^21 = 882.069403450167812280718
    1571689857342118635^15 * 10^21 < 882069403450167812280718 * (10^18)^15.

### Comparison with Live Baselines (`teorth/optimizationproblems`, `constants/49a.md`)

| Reference | Bound | Margin of `C_49a_v4` |
| :--- | :--- | :--- |
| `[Kamieth2026-49a]` (26 states, 218 edges, 8,605 words) | `> 1.571689854470080128*` | `+2.872038507e-9` |
| `[Tir2026-49a-v2]` (21 states, 146 edges, 7,292 words) | `> 1.571689807218387522*` | `+5.0123731113e-8` |
| `[NW2026-49a]` (10 states) | `> 1.571635112267*` | `+5.4745075212e-5` |

## Method and Construction

Building on the 26-state 15-bit Kirschenman-Du automaton of `[Kamieth2026-49a]` (which itself built on `[KirC492026b]` through `[Tir2026-49a-v2]`), we apply parallel bitset outgoing-seed state expansion across both low-popcount (`pc = 4`) and middle-popcount (`pc = 7`) seeds together with exact maximal-relation (`R_max`) free-word harvesting:

- **State 26** (seed `26 -> 2`, `w = 4544`, `pc = 4`): `17` incoming words, `1` outgoing word.
- **State 27** (seed `27 -> 2`, `w = 6336`, `pc = 4`): `6` incoming words, `20` outgoing words.
- **Asymmetric `R_max` free-word harvest**: `+70` safe words across existing edges.
- **State 28** (seed `28 -> 2`, `w = 3764`, `pc = 7`): `355` incoming words, `8` outgoing words.
- **State 29** (seed `29 -> 0`, `w = 32320`, `pc = 7`): `57` incoming words, `2` outgoing words.
- **State 30** (seed `30 -> 0`, `w = 16064`, `pc = 7`): `56` incoming words, `3` outgoing words.

Final automaton statistics:
- `31` states (`0..30`), `K0 = 3` reachability to `{0, 1}` (`min(M^3 finish) = 90`)
- `8,419` minimal reachable symmetric allowed ordered state triples in `R`
- `260` non-empty edges (`+42` over `[Kamieth2026-49a]`)
- `9,200` total 15-bit edge words (`+595` over `[Kamieth2026-49a]`)

## Verification

Run the standalone zero-dependency, zero-float, zero-assert Python 3 stdlib verifier:

```bash
python3 -W error verify_c49a_v4.py
```

### Files

- `automaton.txt`: 31-state, 260-edge, 9,200-word 15-bit Kirschenman-Du automaton with minimal reachable symmetric relation `R` (`8,419` triples).
- `certificate.json`: Exact 24-digit integer Collatz-Wielandt sub-eigenvector and rational bound parameters.
- `verify_c49a_v4.py`: Pure Python 3 stdlib verifier (AST hygiene gate with 0 floats and 0 asserts, exhaustive flat-array binary-trie check of all `566,011` allowed edge triples, exact integer Perron-Frobenius check, and `8/8` planted-error negative controls).
