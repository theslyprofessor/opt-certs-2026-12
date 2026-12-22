# Constant 82a (Essential Minimum of the Zhang-Zagier Height): Certified Lower Bound (v2)

## Result

We establish a strict certified exact rational improvement on the lower bound for the essential minimum $C_{82}$ of the Zhang-Zagier height $h_Z(\alpha) = h(\alpha) + h(1-\alpha)$:

$$C_{82} \;\ge\; \frac{4996653}{20000000} \;=\; 0.24983265$$

| Metric | Value |
|---|---|
| Previous live record (`[Tir2026-82a]`) | `62458159 / 250000000 = 0.249832636` (`M = 656` Poisson poles, `4` polynomials) |
| **New certified lower bound (`C_82a_lb_v2`)** | **`4996653 / 20000000 = 0.24983265`** |
| **Strict improvement** | **`+1.40e-8`** (`+7/500000000`, closing **69.7%** of the remaining gap to the 4-polynomial continuous equilibrium limit `0.2498326561`) |
| Certified 128-bit Arb floor | `[0.2498326500008560 +/- 7.95e-18]` (margin `+8.56e-13`) |
| Certificate size | `c82_lower_poisson_v2.json` (`M = 898` Gaussian-rational Poisson poles, `4` primitive irreducible polynomials) |
| Degree budget $B$ | `255103704742703 / 500000000000000 = 0.510207409485 < 1` (exact) |
| Total measure mass $L$ | `867312773221463 / 10000000000000000 = 0.086731277322 > 0` (exact) |
| Verifier runtime | `29.35s` (`22.50s` energy + `6.82s` across `2,381` adaptive panels, max depth `10`, 8 workers) |
| Planted negative controls | `9 / 9` strictly rejected |

## Verification

Run the standalone zero-float, zero-assert 128-bit Arb verifier:

```bash
python3 verify_c82_poisson_v2.py c82_lower_poisson_v2.json --workers 8 --controls
```

## SHA-256 Digests

- `c82_lower_poisson_v2.json`: `f145b7fcc0b513b6988721165122f93a1a2cf723fea993b2eb85bb3ce56411a7`
- `verify_c82_poisson_v2.py`: `d6097ff3e249f865c9c0b72333d69bf290fd0a5977d2672592ebabc282d53869`
