# Certified Upper Bound $C_{90} \le 13080$ (Constant 90a)

**Theorem.** Every finite covering system of the integers with distinct moduli greater than $1$ has minimum modulus at most $13080$.

This strictly improves the previous world record $C_{90} \le 13081$ ([Ari2026-90a], commit `294c8ff`) by excluding minimum modulus $13081 = 103 \cdot 127$ alongside $[13082, 13099]$, starting from Sonny's certified $K = 13100$ estimates ([Son2026-90a-ub], commit `1114c5b`).

## Mathematical Improvements over [Ari2026-90a]

1. **Two-block cubic-tilt averaging (`compute_tilt_factor`):**
   Weighting the comparison law by $W(\operatorname{supp} R_0) Y^3$ leaves all $\{D_p : 37 \le p \le 10^7\}$ mutually independent and independent of $R_0$. We split $[37, 10^7]$ into two blocks:
   - Small primes $37 \le p \le 2000$: track $D_p \in \{1, 2, 3, 4\}$ (since $4 = 2^2$, this tracks $2^i 3^j$ with $0 \le i < 24$, $0 \le j < 8$).
   - Large primes $2000 < p \le 10^7$: track $D_p \in \{1, 2\}$ ($2^i$ with $0 \le i < 36$).
   Convolving exact downward-rounded integer PMFs at scale $2^{96}$ and charging every unit of unrepresented mass $1$ yields
   $$\mathbb{E}_{\mathrm{tilt}}[\phi(Y/x)] \le \frac{49}{27}\sum_j \max_i \ell(i, j) + \Bigl(1 - \sum_{i,j}\ell(i, j)\Bigr) < 0.175578561840$$
   (down from $< 0.218637$ in [Ari2026-90a]), saving over $7.4 \times 10^{-6}$ on $L_{\mathrm{tail}}^+$.

2. **Exact $W(\operatorname{supp} R_0)$-weighted perturbation (`compute_perturbation_costs`):**
   After iterating the maximal kernels $K_{c_q}$ backwards from $q = p-1$ down to $q = 37$, the pointwise bound $\Delta V_{37}(R_0) \le g_{37}(R_0)$ is multiplied by $W(\operatorname{supp} R_0) > 0$ (retaining the exact Theorem 1++ weights instead of replacing $W$ by $1$). A collapsing-bit DP over $\mathcal{P}_0 = \{2, \dots, 31\}$ computes exact $\mathbb{E}[W(\operatorname{supp} R_0) \mid m_0 \mid R_0]$ and downward-rounded $\mathbb{E}[W(\operatorname{supp} R_0)\mathbf{1}_{\tau(R_0)=h_0} \mid m_0 \mid R_0]$.

3. **Exact scalar continuation $B_{\mathrm{up}}(h)$ and exact reciprocal-branch slope:**
   For stages $p < 250$ (covering the expensive moduli $13081, 13082, 13083, 13091, 13095, 13098$), we replace the loose quadratic bound $V_d \le h^2 d^2 U_p^{(2)}$ with an outward-rounded exact scalar continuation $V^{\mathrm{scal}}(p, h d)$ up to $Q_{\mathrm{cut}} = 1500$ plus quadratic tail $U_{Q_{\mathrm{cut}}}^{(2)}$. On the reciprocal branch $a \le a_{\max}(h) < \delta_p$ with $B_{\mathrm{up}}(h) \le 1 - a_{\max}(h)$, we use the exact monotone slope bound $B_{\mathrm{up}}(h) / (c_p (1 - a_{\max}(h))^2)$ instead of $c_p B_{\mathrm{up}}(h)$.

4. **Additional excluded divisors $E$ on $(10^{10}, 10^{13}]$:**
   Summing over all $3{,}745{,}563$ $\mathcal{P}_0$-smooth integers in $(10^{10}, 10^{13}]$ recovers $E > 0.000088465440535$.

## Certified Numerical Summary

| Quantity | Certified Bound (Zero-Float Exact Rational/Integer) |
| --- | --- |
| Parent $K = 13100$ sum (MPFR & Arb logs) | $< 0.999885171263$ |
| Parent $L_{\mathrm{tail}}^+$ vs recomputed cubic majorant $T_3$ | $L_{\mathrm{tail}}^+ - T_3 \ge 198 \cdot 2^{-256}$ (MPFR), $\ge 297 \cdot 2^{-256}$ (Arb) |
| Two-block cubic tilt multiplier $\rho$ | $\le 0.175578561840$ |
| Additional smooth-divisor credit $E$ | $\ge 0.000088465440535$ |
| Total perturbation cost for all $19$ moduli in $[13081, 13099]$ | $\le 0.000341846577166$ |
| **Final $U_{\mathrm{tot}}$ (MPFR route)** | **$\le 0.999995337295353 < 1$** |
| **Final $U_{\mathrm{tot}}$ (Arb route)** | **$\le 0.999995337295353 < 1$** |
| **Strict margin $1 - U_{\mathrm{tot}}$** | **$\ge 0.000004662704647$** |

## Reproduction

Requires Python 3.11+ standard library only (zero external dependencies, zero floating-point arithmetic, AST-audited for zero `assert` and zero `float`).

```sh
python3 -I -B verify_c90a_13080.py
python3 -I -O -B verify_c90a_13080.py
python3 -I -B run_negative_controls.py
```

- Verifier runtime: ~25.8s user (~27.1s wall).
- Adversarial negative controls: 10/10 rejected (~27.2s user / ~28.2s wall), including SHA-256 tampers (cert, MPFR, Arb), $10^{-9}$ `L_tail_hi` reduction, $+1$ unit $\delta_{37}$ perturbation, invalid distortion domain, divergent Dusart tail, AST `float`/`assert` injection, and tightness check rejecting $C_{90} \le 13079$ ($U_{\mathrm{tot}} \ge 1.000051576$).

## Files

- `verify_c90a_13080.py`: Self-contained zero-float exact verifier (checks both MPFR and Arb parent routes).
- `run_negative_controls.py`: 10-control adversarial test suite.
- `cert_90a_ub.json`, `mpfr.txt`, `arb.txt`, `LICENSE-Sonny`: Pinned parent certificate and verification logs from [SonnyChecksIn/erdos-covering-90a-ub](https://github.com/SonnyChecksIn/erdos-covering-90a-ub/tree/1114c5b51b0cd78d1145a5005fed5047445457e1) (commit `1114c5b`, MIT License).
