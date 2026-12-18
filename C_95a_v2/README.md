# Improved Upper Bound for the Schrijver-Seymour-Winkler Ring Loading Constant (`C_95a`)

## Theorem

For every integer $m \ge 1$ and all real numbers $u_i, v_i \ge 0$ with $u_i + v_i \le 1$ ($1 \le i \le m$), there exist choices $z_i \in \{v_i, -u_i\}$ such that

$$\max_{0 \le k \le m} \left| \sum_{i \le k} z_i - \sum_{i > k} z_i \right| \le \frac{24405}{19604} \approx 1.2448990002.$$

Consequently, the Schrijver-Seymour-Winkler ring loading constant satisfies

$$C_{95} \le \frac{24405}{19604}.$$

By the uncrossing reduction of Schrijver, Seymour, and Winkler [SSW1998], this implies $L \le L^* + \frac{24405}{19604} D$ for the ring loading problem.

### Comparison with Prior Bounds

| Source | Quarter width $Q$ | Marking radius $T$ | Bound $(5Q-1)/(4Q)$ | Decimal | Margin of this work |
| --- | --- | --- | --- | --- | --- |
| Live `constants/95a.md` ([Xu2026-95a-v2]) | $50$ | $42$ | $249/200$ | $1.2450000000$ | $99/980200 \approx 1.0100 \times 10^{-4}$ |
| Open PR #1140 ([Arifuddin2026]) | $4999/100$ | $42$ | $24895/19996$ | $1.2449989998$ | $2450/24500099 \approx 1.0000 \times 10^{-4}$ |
| **This work (`C_95a_v2`)** | **$4901/100$** | **$201/5$** | **$24405/19604$** | **$1.2448990002$** | **(breaks $1.2449$)** |

The improvement over the live catalog bound $249/200$ is $99/980200$, which is $101\times$ larger than the $1/999800$ gain of PR #1140.

## Key Structural Improvements

The proof builds on the two-cut common-rule framework of Qian [Qian2026] and the joint-deficit, lifted-projection, two-test winding framework of Xu [Xu2026-95a-v2] and PR #1140, introducing five synchronized parameter and structural sharpenings that lower the quarter width from $Q = 50$ (and $Q = 49.99$) down to $Q = 4901/100 = 49.01$:

1. **Decoupled rational marking radius $T = 201/5 = 40.2$ (eliminating period overrun):**
   In both [Xu2026-95a-v2] ($Q = 50$) and PR #1140 ($Q = 49.99$), the marking radius was held at $T = 42$, forcing the full-period anchor comparison $q + 4A(T) = Q + 2T + 8$ against $W(T) = 2Q + T$ to saturate at $Q = T + 8 = 50$ (and to overrun by $1/100$ at $Q = 49.99$). Because the terminal exit requires only $Q - 20 > \gamma = Q - T/2$ (that is, $T > 40$), setting $T = 201/5 = 40.2$ gives $\gamma = Q - T/2 = 2891/100 = 28.91$ and restores strict positive margin in the full-period bound:
   $$q + 4A(T) = 45.01 + 92.40 = 137.41 < 138.22 = W(T).$$
   No overrun occurs at any $k \le T$, eliminating the extra negative-period retained-descent case needed at $T = 42$.

2. **Compact moving-anchor band $[24.80, 25.21]$ with radius $22.80$:**
   Every $F$-coordinate in $[2, a] = [2, 47.01]$ lies within $22.80$ of the left endpoint $24.80$, and every $G$-coordinate in $[3, a+1] = [3, 48.01]$ lies within $22.80$ of the right endpoint $25.21$. Four-cycle consistency holds across all $k \le T$ since $2(22.80) + 0.01 + 4A(T) = 138.01 < 138.22 = W(T)$. Every same-lift distance $D \le q$ is covered uniformly without splitting at $k > 41.9$.

3. **Sharp joint-deficit junction bound ($\eta = 199/200$, $J_{\max} = 3801/200 = 19.005$):**
   In the orientation junction argument, assuming a junction increment exceeds $k + 20 - \eta$ yields $M < \sigma A_F < M + \eta$ and $|\pi| > b - \eta$, which by the joint deficit bound $A_t + A_{-t} < 2f$ forces $f > 2 - \eta$, $A_{-t} < \eta$, and controlled suffix error $< 2 + 3\eta$ on $-t$. Setting the recovery cutoff to $C_{\mathrm{rec}} = 38$ (which satisfies $C_{\mathrm{rec}} < q - 6 = 39.01$ and $C_{\mathrm{rec}} < Q + 2 = 51.01$) leaves both cases contradictory whenever
   $$M - 4 + 5\eta < C_{\mathrm{rec}} < q - 4 - 3\eta, \qquad M + \eta < q - 4 - 3\eta,$$
   which holds for any $\eta < 1$. Choosing $\eta = 199/200$ gives $M - 4 + 5\eta = 37.985 < 38 < 38.025 = q - 4 - 3\eta$ and $M + \eta = 38.005 < 38.025$, establishing the sharp junction bound $k + 19.005$. This clears the exit-representative inequalities $20 + J_{\max} = 39.005 < 39.01 = Q - 10$, $18 + J_{\max} = 37.005 < 37.01 = M$, and $T + J_{\max} = 59.205 < 60.02 = 2(Q - 19)$.

4. **Recalibrated orientation and descent thresholds ($C_0 = 36$, $\mathrm{short} = 3$, $\mathrm{long} = 41/10$):**
   Raising the short-edge threshold for $\beta > 9$ to $\mathrm{short} = 3$ allows $m = 2\beta - 2.9$ on $9 < \beta < 10$ (and $m = 2\beta + 0.1$ on $0 < \beta \le 9$), lowering the margin requirement from $37.9 < M$ to $35.1 < M = 37.01$. Lowering the large-discrepancy cutoff to $C_0 = 36$ (with $m = \min(1/10, E)$ at $\beta = 0$) gives $36.1 < M$ while keeping $2(C_0 - 8) = 56 > Q = 49.01$. All 99 descent classification systems remain infeasible under exact Fourier-Motzkin elimination.

5. **Symmetric $12 + 12$ terminal window split and $[1, 2]$-step winding grid:**
   In the terminal exit argument, splitting the 24-edge window into two runs of 12 edges (instead of 14 and 10) reduces the maximum spread of a cut-free run from $32$ to $26$ (half-spread $\le 13$), lifting the backward-test gap from $Q - 18$ to $Q - 15 = 34.01 > 30 = 60/2 > (T + J_{\max})/2$. The 48-label winding grid uses 22 steps of length $2$ and a single central step of length $101/100$ between $24$ and $25.01$, staying strictly inside $[1, 2]$ so the full-edge $k + 10$ bound holds on every edge ($E - 6 - f = Q - 4 + \lambda - f > Q - 4.99 > Q - 6$) and every edge intersecting $19 < S < 21$ retains exact length $2$.

## Parameter Summary

All parameters live in [certificate.json](certificate.json):

- $Q = 4901/100$, $H = 2Q = 4901/50$, $N = 4Q = 4901/25$, $h = Q - 1 = 4801/100$
- $q = Q - 4 = 4501/100$, $a = Q - 2 = 4701/100$, $M = Q - 12 = 3701/100$
- $T = 201/5$, $\gamma = Q - T/2 = 2891/100$
- $\eta = 199/200$, $J_{\max} = 20 - \eta = 3801/200$, $C_0 = 36$, $C_{\mathrm{rec}} = 38$
- $\mathrm{short} = 3$, $\mathrm{long} = 41/10$, $h_{\mathrm{neg}} = 31$, $h_{\mathrm{pos}} = 29$, $\mathrm{split\_run} = 12$
- Moving anchors: $[2480, 2521, 2280]$ (in hundredths, step $1/100$)
- Odd cycles: $n = 23$ ($47$ edges each, step $\delta = q/23 = 4501/2300 \in (0, 2)$)
- Winding grid half-steps: $[200]^{11} + [101] + [200]^{11}$ (in hundredths, summing to $4501/100 = q$)

## Exact Verification

Run the standalone pure-Python exact rational verifier (standard library only, zero float literals, zero `float()` calls, zero `assert` statements):

```sh
python3 -W error verify_c95a_v2.py
```

The verifier independently checks:

- **1,651 exact rational checks** covering schema, bound and gain identities, strip parameters, both 47-edge odd cycles, moving-anchor coverage and consistency, orientation/rise inequalities, inset bounds, all 48 winding-grid vertices, row-exit tests and boundary trials, terminal exit bounds, **99** exact Fourier-Motzkin descent contradictions, and **36** exact Fourier-Motzkin antipodal row-exit contradictions.
- **45/45 exact rational QF_LRA implications** in [lra_implications.smt2](lra_implications.smt2), proved `UNSAT` directly via pure-Python `fractions.Fraction` Fourier-Motzkin elimination.
- **20/20 planted-error negative controls**, mutating every major parameter (`quarter`, `radius`, `eta`, `junction`, `short`, `long`, `c_rec`, `split_run`, `anchor`, `steps`, `bound`) and confirming that every invalid certificate is rejected.

## Scope Note

As in PR #1140, the finite arithmetic, Fourier-Motzkin eliminations, and 45 QF_LRA proof implications are mechanically verified in exact rational arithmetic by `verify_c95a_v2.py`. The surrounding all-length strip-path and winding argument adapts [Qian2026], [Xu2026-95a-v2], and PR #1140 with the exact parameter and structural modifications documented above, and has not yet been formally re-checked in Lean 4.
