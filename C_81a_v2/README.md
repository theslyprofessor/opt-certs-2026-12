# C_81a (Brun's Constant) Upper Bound Record v2

Certified upper bound on Brun's constant $B_2$ (Tao's constant `C_81a`, on the exact same `[OAI26e]` zero-theorem basis, twin-prime constant $C < 1.320324$, cutoff $V = 43.399$, ramp width $h = 0.35$, and Chaffin finite prefix bound $B_{\mathrm{rem}} \le 184158884967281558953693/10^{23}$ as `[Gu2026]`, `[Tir2026-81a]`, and `[NW2026-81aU]`):

$$C_{81a} < \frac{2076042}{10^6} = 2.076042 \qquad (\text{certified enclosure } 2.0760415264).$$

## Comparison vs Prior Records

| Reference | Upper Bound | Gain of v2 |
| --- | --- | --- |
| `[Gu2026]` | `2.076423*` (certified `2.076422014`) | `-3.81e-4` (`-3.80e-4` vs certified) |
| `[Tir2026-81a]` | `2.076299*` (certified `2.0762963712`) | `-2.57e-4` (`-2.55e-4` vs certified) |
| `[NW2026-81aU]` | `2.076091*` | `-4.95e-5` (`2.0760415264` vs `2.076091`) |
| **This record (v2)** | **`2.076042`** (certified `2.0760415264`) | **New record** |

## Summary of Improvements

All improvements are proved from scratch and certified in exact `fractions.Fraction` + integer binary-search arithmetic inside `verify_c81a_v2.py`:

1. **Elementary $z^{-1/2}$ weight-sum error theorem**: Using the convolution majorization $|c(k)| \le (c_{\mathrm{lin}} * c_{\mathrm{sq}})(k)$, the power-series bound $0 \le E_2(s) \le s^2/24$ (giving $|E(x)| \le 5x^2$), a strictly unimodal piecewise rational upper envelope $f_{\mathrm{uni}}(t) \ge |E(t^2)|/t^2$ on $[0, \infty)$ with tail $t \ge 5$, the layer-cake identity with exact mod-210 discrepancy $J_0 = 106/35$, and $P_\sigma$ Euler-product bounds, we certify:
   - $|G(z)/b - \log z - A| \le 1.00845165 \, z^{-1/2}$ for $z \ge z_0$,
   - $|G(z)/b - \log z - A| \le 1.10084077 \, z^{-1/2}$ for $z \ge z_0/2$.
   This improves the decay from $E_v = e^{-(v-V)/10}$ to $E_v = e^{-(v-V)/8}$, tightening both $\epsilon = 0.0015940944$ and the Laplace integrals $I_2, I_3$ in $P_0$.
2. **Exact mod-210 discrepancy constants**: Exhaustive verification over residues mod $210$ gives $B_{\mathrm{dec}} = 53/35$ (vs Gu's relaxed $8$) and $J_0 = 106/35$ (vs Gu's $16/3$).
3. **Dual tangent points in Eq. (17)**: Separate concavity tangent points $(x_{0,b}, x_{1,b}) = (31/10, 32/10)$ for bulk terms $J_1, J_2$ and $(x_{0,r}, x_{1,r}) = (23/10, 21/10)$ for ramp and auxiliary terms $J_3$ through $J_6$, together with $(t, a, B_0) = (24/100, 568/1000, 22/100)$.
4. **Exact rational enclosures in $J_5$ and Eq. (8)/(15)**: $\Gamma(1/3) < 2.67900540$ (vs $2.84$), $\sum_{(g,210)=1} g^{-4/3} < 1.36449309$ (vs $1.52$), exact $\max_{x \ge 0} e^{-x}(a - 1/2 + x/4) = \frac{1}{4} e^{4a - 3}$, and exact $c_8, c_{16}$.

## Breakdown of Certified Enclosure

- $B_{\mathrm{rem}} \le 1.8415888497$
- $P_0 \le 0.2294688980$
- $8\delta F_0 \sqrt{\mathcal{A}\mathcal{B}} \le 0.0049837787$
- **Total**: $B \le 2.0760415264 < 2.076042$

## Reproduction & Audit

```bash
python3 -W error verify_c81a_v2.py
```

- Pure Python 3 stdlib (`__future__`, `fractions`, `json`, `platform`, `time`)
- `0` AST float literals, `0` AST float/unsafe calls, `0` `assert` statements
- `7/7` planted-error negative controls strictly refused
- Runtime: ~2.8s on Apple Silicon (ARM64 macOS)

## Checksums (SHA-256)

- `verify_c81a_v2.py`: `581e347659053a2b818f8a2a9f428131afa55c06cc768f22417822c17bf19c3c`
- `certificate_c81a_v2.json`: `bf5dc1f6bf02b39cbb49d41f3056c2ed0359a136385369b6e979b63e29fa5fa0`
