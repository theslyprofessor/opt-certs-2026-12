# Erdős-Szemerédi 3-Sunflower-Free Capacity ($C_{49a}$) Lower Bound Certificate v5

Certified exact strict lower bound:

$$
C_{49a} = \mu_3^{\mathrm{S}} > \frac{1571689857736517686}{10^{18}} = 1.571689857736517686
$$

- Improvement over `[Tir2026-49a-v3]` (`> 1571689857342118635 / 10^18`): `+3.94399051e-10`.
- Improvement over `[Kamieth2026-49a]` (`> 1571689854470080128 / 10^18`): `+3.266437558e-9`.
- Automaton: `37` states, `280` non-empty edges, `9,304` 15-bit words (`+6` states, `+20` edges, `+104` words over `[Tir2026-49a-v3]`).
- Built by exact 1-bit popcount-preserving outgoing-seed expansion from `[Tir2026-49a-v3]`'s `pc=7` high-bit seeds (adding states `31..36`, notably states `33` and `35` with `47` incoming words each) under the full Kirschenman-Du walk-lemma closure and same-destination injectivity constraints.
- Exact 24-digit integer Collatz-Wielandt sub-eigenvector (`K0_init = 3`, `min(M^3 finish) = 90`) certifies `rho(M) >= 882069406770358510355871 / 10^21` and `1571689857736517686^15 * 10^21 < 882069406770358510355871 * (10^18)^15`.

## Verification

Standalone zero-float, zero-assert Python 3 standard library verifier (`verify_c49a_v5.py`, AST hygiene gate, exhaustive flat-array binary-trie check over all `775,557` allowed edge triples, `0` violations, `8/8` planted negative controls rejected):

```bash
python3 -W error verify_c49a_v5.py
```

## AI Disclosure

Automaton state expansion, Collatz-Wielandt certification, and verifier packaging were prepared with AI assistance under Nakul Tiruviluamala's direction, review, and full local replay.
