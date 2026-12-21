# Certified Upper Bound $C_{90} \le 12996$ (Constant 90a)

**Theorem.** Every finite covering system of the integers with distinct moduli greater than $1$ has minimum modulus at most $12996$.

This strictly improves the previous world record $C_{90} \le 12999$ ([Zhou2026-90a], commit `0b278c19dd86`) by excluding all three non-$\mathcal{P}_0$-smooth moduli in $[12997, 12999]$ (`12999 = 3 * 7 * 619`, `12998 = 2 * 67 * 97`, `12997 = 41 * 317`), using Sonny's frozen distortion schedule ([Son2026-90a-ub], commit `1114c5b`).

## Mathematical Bridge (Directional-Convexity Preservation of Mod-4 Correction)

Because none of $\{12997, 12998, 12999\}$ is $\mathcal{P}_0$-smooth ($\mathcal{P}_0 = \{2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31\}$), adjoining them to a $K = 13000$ system leaves all $\mathcal{P}_0$-smooth classes, Shearer weights $Q_U$ and $W(T)$, uncovered probabilities $s_U$, and binary marginals $D_{T, b}$ identically unchanged.

At stage $p = 37$, each added modulus $m = m_0 m_1$ ($m_1 > 1$) adds a nonnegative input increment $\Delta A(n) \ge 0$ to the nested history $A(n)$, with $\Delta A(2^e N) \ge \Delta A(N) \ge 0$ for every odd $N$ and $e \ge 1$ (since $m_0 \mid N \implies m_0 \mid 2^e N$). Because $\Phi_{37}$ is monotone increasing and directionally convex ([Zhou2026-90a], Section 1):
$$F_{\mathrm{new}}(2^e N) - F_{\mathrm{new}}(N) = \Phi_{37}(A(2^e N) + \Delta A(2^e N)) - \Phi_{37}(A(N) + \Delta A(N))$$
$$\ge \Phi_{37}(A(2^e N) + \Delta A(N)) - \Phi_{37}(A(N) + \Delta A(N)) \ge \Phi_{37}(A(2^e N)) - \Phi_{37}(A(N)) = F(2^e N) - F(N).$$
Hence $f_T^{\mathrm{new}} \ge f_T$ for every $T \subseteq O$, $\alpha_*^{\mathrm{new}} \ge \alpha_*$, and the entire mod-4 deduction $\Gamma$ of [Zhou2026-90a] remains valid with the exact same lower bound.

## Certified Numerical Summary

| Quantity | Certified Bound (Zero-Float Exact Rational/Integer) |
| --- | --- |
| Exact $K = 13000$ Shearer $Q_{\mathcal{P}_0}$ | `0.8367053363522214...` (matches Zhou logs to $10^{-16}$) |
| Perturbation cost $n = 12997 = 41 \cdot 317$ | $\le 0.000004491705075$ |
| Perturbation cost $n = 12998 = 2 \cdot 67 \cdot 97$ | $\le 0.000037399871395$ |
| Perturbation cost $n = 12999 = 3 \cdot 7 \cdot 619$ | $\le 0.000003568054339$ |
| **Total 3-modulus perturbation cost $\Delta \widetilde{E} F$** | **$\le 0.000045459630807$** |
| **Final $U_{\mathrm{tot}}$ (Zhou `main` route)** | **$\le 0.999977951998007 < 1$** (margin $\ge 2.2048 \times 10^{-5}$) |
| **Final $U_{\mathrm{tot}}$ (Zhou `cross` route)** | **$\le 0.999968184911250 < 1$** (margin $\ge 3.1815 \times 10^{-5}$) |
| **Final $U_{\mathrm{tot}}$ (Zhou `alternate` route)** | **$\le 0.999958941093527 < 1$** (margin $\ge 4.1058 \times 10^{-5}$) |

## Reproduction

Pure Python 3.11+ standard library only (zero external dependencies, zero floats, zero `assert`, self-AST-audited):

```sh
python3 -I -B verify_c90a_12996.py
python3 -I -O -B verify_c90a_12996.py
python3 -I -B run_negative_controls.py
```

- Verifier runtime: `~1.11s`.
- Adversarial negative controls: `8/8` rejected (SHA-256 tampers on cert/main/alt/cross, schedule domain corruption, $\mathcal{P}_0$-smooth/tightness guard at `min_mod = 12996`, AST `float` injection, AST `assert` injection).
