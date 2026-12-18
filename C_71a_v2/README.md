# C_71a Record: Fourier Entropy-Influence Lower Bound

## Main Result

We prove the strict lower bound on the Fourier Entropy-Influence (FEI) constant $C_{71}$ (and its monotone restriction $C_{\mathrm{mon}}$):

$$
C_{71} \ge C_{\mathrm{mon}} > \frac{65218511676824}{10^{13}} = 6.5218511676824.
$$

### Comparison with Live Baselines (`teorth/optimizationproblems`, `constants/71a.md`)

| Reference | Bound | Status in catalog | Margin of this record |
| :--- | :--- | :--- | :--- |
| `[Vat2026]` / `[WM2026]` | $> 6.521851167347822397$ | Unasterisked best | $+3.345776 \times 10^{-10}$ |
| `[Gu2026]` | $> 6.52185116767$ | Asterisked | $+1.24 \times 10^{-11}$ |
| `[Kaw2026-71a]` | $> 6.521851167681$ | Asterisked best | $+1.4 \times 10^{-12}$ |
| **This record (`C_71a_v2`)** | **$> 6.5218511676824$** | **New record** | - |

## Mathematical Construction

### 1. Biased Composition Potential

For any Boolean function $f : \{-1, 1\}^n \to \{-1, 1\}$ with mean $z = \hat{f}(\emptyset)$, spectral entropy $H(f) = \sum_S h(\hat{f}(S))$ where $h(t) = -t^2 \log_2(t^2)$, and total influence $I(f) = \sum_S |S|\hat{f}(S)^2$, define:

$$
\eta(z) := h(z) + h\bigl(\sqrt{1 - z^2}\bigr), \qquad
\Psi(f) := H(f) - \eta(z) - C\bigl(I(f) - 1 + z^2\bigr).
$$

For a balanced function ($z = 0$), $\eta(0) = 0$ and $\Psi(f) > 0$ is equivalent to $H(f) / (I(f) - 1) > C$, which by the O'Donnell-Tan composition theorem implies $C_{71} \ge C_{\mathrm{mon}} > C$. When a monotone outer function $f$ is composed with independent monotone gates $G_1, \dots, G_n$ of means $x_1, \dots, x_n$, the potential decomposes exactly as

$$
\Psi\bigl(f(G_1, \dots, G_n)\bigr) = \Psi_x(f) + \sum_{i=1}^n \pi_i(x)\,\Psi(G_i),
$$

where $\pi_i(x) = \partial \mathbb{E}[f(x)] / \partial x_i$ is the pivotal probability of coordinate $i$ under the product distribution with coordinate means $x$.

### 2. Core Geometry and Fixed-Point Auxiliary Blocks

We use the 9-variable 2-vs-2 line partition $w$ of the affine plane $\mathrm{AG}(2,3)$: $w(x) = +1$ if $x$ contains an all-1 row or column, $w(x) = -1$ if $x$ contains an all-0 diagonal line, and $w(x) = 0$ on the remaining 18 inputs, which form 9 isolated gap edges $(x_{\mathrm{low}}^{(i)}, x_{\mathrm{high}}^{(i)})$ differing only in coordinate $i$. The verifier checks all $2^9 = 512$ inputs exhaustively for:
- Exact value counts $247 / 18 / 247$ and monotonicity across all $9 \times 256$ hypercube edges.
- Exact isolation of the 9 gap edges and exact integer Walsh-Hadamard transform with degree-1 values $114$.
- The exact anti-automorphism $\sigma(r, c) = ((r+c) \bmod 3, (r-c) \bmod 3)$ fixing coordinate $0$, mapping axes $\{1, 2, 3, 6\}$ to corners $\{4, 5, 7, 8\}$, and satisfying $w(\sigma(\neg x)) = -w(x)$, which guarantees exact balance $\mathbb{E}[F_{\mathrm{closing}}] = 0$ for the closing gate.

From $w$, we form the coupled balanced base towers $A = \mathrm{base}(16)$ and $F = \mathrm{base}(17)$ of `[Vat2026]` / `[Gu2026]` with $m(F) = p(A)^4 \in (0.0024, 0.0025)$.

### 3. Bottom-State Multi-Scale Round Architecture

Prior positive-bias constructions (`[Gu2026]`, `[Kaw2026-71a]`) maintain the inductive state gate $G$ at the top bias scale $b_{\mathrm{top}} \approx 4.4 \times 10^{-4}$ and rebuild an auxiliary lower-scale gate $y$ from scratch via an 8-joint chain on every round, paying substantial influence-budget ($\Gamma$) overhead.

We instead place the single inductive state gate $G$ at a $16\times$ lower bottom scale $b \in [274 \times 10^{-7}, 278 \times 10^{-7}]$ (split at $b_{\mathrm{mid}} = 2765 \times 10^{-8}$) and expand upward once via four 9-ary balanced `AG(2,3)` expanders:

$$
H_0 = G, \qquad H_{k} = \mathrm{expand}_9(H_{k-1}) \quad (k = 1, 2, 3, 4).
$$

This single 4-gate ladder supplies all scales needed inside the 4-level edge-gate arm simultaneously with negligible overhead:
- Level 0 axes: $H_4$ (top scale $\approx 16.13\,b \approx 4.46 \times 10^{-4}$).
- Level 0 corners: a single corner gate fed by $H_3$ (half-top scale $\approx 8.05\,b$, much closer to the continuous optimum $0.60\,b_{\mathrm{top}}$ than $1.0\,b_{\mathrm{top}}$).
- Level 1 axes: $H_1$ (scale $\approx 2.004\,b \approx 0.124\,b_{\mathrm{top}}$).
- Level 2 axes: $H_0$ on the final joint of the low branch only (and $0$ otherwise).
- Post-composition: six sequential joints followed by one 8-ary expander $\mathrm{expand}_8$.

This produces two strictly concave branches ($b M'(b) / M(b) < 1$ on both branches) with an ultra-narrow $1.46\%$ invariant interval:
- **Low branch** ($b \in [274 \times 10^{-7}, 2765 \times 10^{-8}]$, 5 plain joints + 1 `ax2` joint + $\mathrm{expand}_8$): $M_{\mathrm{low}}(b)/b \in [1.005064630, 1.005064654]$, $b M'_{\mathrm{low}}(b)/M_{\mathrm{low}}(b) \in [0.999996430, 0.999998363]$.
- **High branch** ($b \in [2765 \times 10^{-8}, 278 \times 10^{-7}]$, 6 plain joints + $\mathrm{expand}_8$): $M_{\mathrm{high}}(b)/b \in [0.992644245, 0.992644263]$, $b M'_{\mathrm{high}}(b)/M_{\mathrm{high}}(b) \in [0.999996150, 0.999997321]$.

### 4. Exact 3rd-Order Entropy Remainder and Lyapunov Induction

To tighten the interval enclosure of $h(c + \Delta) = -y^2 \log_2(y^2)$ for non-zero base Fourier coefficients $c$, we use the exact 3rd-order Lagrange Taylor remainder ($h'''(y) = -4 / (y \ln 2)$):

$$
h(c + b t) = h(c) + h'(c)\,b t + \bigl(-2\log_2|c| - 3/\ln 2\bigr) b^2 t^2 - \frac{2}{3\xi\ln 2}\,b^3 t^3, \qquad \xi \in [c, c + b t].
$$

With Lyapunov potential $\rho(G) := \Psi(G)/b + A b - \delta$ ($A = 12$, $\delta = 1/1000$, satisfying $\delta - A b_{\max} > 0$), both branches satisfy:
- Invariance: $M(b) \in [b_{\min}, b_{\max}]$.
- Strict concavity: $0.9999 \le b M'(b)/M(b) \le 1$ and $k = g_e + A a(a - 1) < 0$.
- Strict per-round drift while $\rho(G) < 0$: $\rho(T(G)) - \rho(G) \ge \gamma_{\mathrm{step}} > 2.438 \times 10^{-7}$.

### 5. Explicit Finite Seed and Closing Gate

Define the 20-variable monotone seed gate:

$$
G_0(z, y_1, \dots, y_{14}, u_1, \dots, u_5) = z \lor \Bigl(y_1 \land \dots \land y_{14} \land \bigl(u_1 \lor u_2 \lor u_3 \lor (u_4 \land u_5)\bigr)\Bigr).
$$

Exhaustive verification over $\{0,1\}^5$ confirms $h(u_1,\dots,u_5)$ is monotone with $29$ ones and $I(h) = 11/16$, giving exact mean $b_0 = 29 / 2^{20} \in [274 \times 10^{-7}, 278 \times 10^{-7}]$, exact influence $I(G_0) = 131169 / 131072$, and $\rho(G_0) > -174.517468$. At most $N \le 715{,}689{,}135$ rounds produce a finite monotone gate $G$ with $\rho(G) \ge 0$, hence $\Psi(G) > 0$. Feeding $G$ into the 4 axes and its monotone dual $-G(-x)$ into the 4 corners of $A$ yields a finite balanced monotone function $F$ with $\Psi(F) > 1.52 \times 10^{-9} > 0$, proving $C_{71} \ge C_{\mathrm{mon}} > 6.5218511676824$.

## Verification

Run the standalone zero-float verifier:

```bash
python3 -W error verify_c71a_v2.py
```

### Files

- `certificate.json`: Exact rational parameters and architecture specification.
- `verify_c71a_v2.py`: Pure Python stdlib verifier (224-bit integer intervals, zero float literals/calls, zero `assert` statements, self-checked AST hygiene gate, and 8/8 planted-error negative controls).
- `README.md`: Mathematical proof and verification guide.
