# A uniform cutoff of 1,760 for the Erdős–Gyárfás balanced colouring conjecture

Rob Sneiderman · 15 December 2026

**Theorem.** For every integer $r\ge 1760$, every colouring of the edges of $K_{r^2+1}$ from a palette of $r$ colours has a set of $r+1$ vertices spanning at most $r-1$ colours. In the notation of [101a](https://github.com/teorth/optimizationproblems/blob/main/constants/101a.md), this gives $R\le1760$. The conjecture asks for $R=3$.

This is an adaptation of Robert F. Tilley Jr. (G-14, Inc.), [*A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture*, version 1.0](https://doi.org/10.5281/zenodo.25251931). I use his graph reduction, ordered private cliques, rank tests, and construction extending a deficient vertex or pair to an independent set. The changes below concern the three-deficit estimate in §3, how it feeds the schedule in §4, and the error estimate in §5.6. The [Lean proof](proof/Statement.lean) includes the underlying graph argument.

## 1. Exclude the receiving row

Suppose there is a counterexample. In the colour graph supplied by Tilley's reduction, take the ordered private cliques with deficits $b_i=r-|C_i|$ in nonincreasing order. We have $\sum_i b_i\le r-1$. Use one-based indices here. Lean starts at zero.

The direct test in §3 compares the charge arriving at a row with its reserve. The first two rows are treated individually and the other rows are pooled. Consider a pooled recipient $j$. Write $d_j=b_j/(r-1)$, $s_j$ for its reserve, $o_j$ for its owned mass, and $u,k$ for the coefficients of its class. The test gives $k\ge0$ and $0\le o_j\le2(1-u)$. The reserve identity and the bound on missing edges give

$$
2s_j\le 2(1+k)d_j-o_j(2(1-u)-o_j)\le 2(1+k)d_j.
$$

If the direct test fails, its obstruction value $b$ satisfies $b\le s_j$. Thus $d_j\ge b/(1+k)$. The recipient belongs to the pool but sends no charge to itself. If the first two scaled deficits have lower bounds $a,x$, the available sender mass is therefore at most

$$
1-a-x-\frac{b}{1+k}.
$$

This deduction is used only under the failure hypothesis. For either individually treated recipient the test already omits its own charge. See [the incoming sum and reserve estimate](proof/LowNewRankPlan.lean).

## 2. Apply a second three-row bound only after the first test fails

Put $(D,Y,Z)=(b_1,b_2,b_3)/(r-1)$ and $T(n)=\sum_{i>n} b_i/r$. The two normalizations differ. Tilley's Proposition 4 gives $D+Y+Z>0.413$ in his range. Here the two rational covers give the following implications for $r\ge1750$ under the graph hypotheses.

| Hypothesis in addition to the reduction | Conclusion | Plans including the initial one |
| --- | --- | ---: |
| None | $D+Y+Z>0.417$ | [186](proof/LowNewRankCover.lean) |
| $Z>0.036$ | $D+Y+Z>0.436$ | [213](proof/LowHighRankCover.lean) |

The first estimate gives $T(3)<0.583$. At rank three the first test has price $0.03605$. If $b_4/r$ is at most that price, the block applies. Otherwise $b_3\ge b_4>0.03605r$, so $Z>0.036$ for the very same ranking. This is the extra hypothesis for the second cover. Indeed, under $D+Y+Z\le0.436$ and $Z>0.036$ we have $D+Y<0.4$, $D<0.364$ and $Y<0.2$. It suffices to exclude that restricted region. We obtain $T(3)<0.564$, and hence $T(4)<0.52795$. The [conversion](proof/LowTailSwitch.lean) uses the strict inequality on integer deficits.

## 3. Keep the same excess in both terms

In the second pass of Tilley's §5.6 let $d\in[-\eta,x]$ be the actual excess of the remaining set. At fixed scale $M$ write $Q(d)$ for the minimum of the two affine load bounds in [the load estimate](proof/LowTry1760TightLoad.lean). Let $q(d)=c(1+d-u)+b$ be either affine bound, and fix the width $w=M\min(aQ(x),\mathrm{cap}\cdot A)$. These letters refer to the extension step, independently of §1 above.

At the actual $d$ the load is nonnegative and bounded by $q(d)$. Applying the [global cost estimate](proof/LowTry1760GlobalFee.lean) at that $d$ bounds the cost by

$$
F_q(d)=\max\{d^2,(w-d)^2\}+\epsilon\left((K+M q(d))^2-K\right).
$$

For either affine bound, $F_q$ is convex because $\epsilon\ge0$. Consequently $F_q(d)\le\max\{F_q(-\eta),F_q(x)\}$. Both error terms use the same endpoint. The two affine bounds give two valid upper bounds, so we may take their minimum and retain the previous estimates as well. This order of operations avoids needing the minimum of convex functions to be convex. See [the endpoint lemma](proof/LowTry1760FeeEnds.lean) and [its application](proof/LowTry1760RefineEstimate.lean).

## 4. Force a block to apply

The [schedule](tables/schedule.tsv) has nine tests at ranks 3 through 11, 22 at rank 12 and nine at rank 13. The 40 blocks use [279 rows](tables/rows.tsv). If a test at rank $n$ and price $a$ fails, then $b_{n+1}/r>a$. Ordering gives $T(k)<0.564-(k-3)a$ for $3\le k\le n+1$ once the stronger estimate is available. At the last block simultaneous failure would give

$$
0\le T(14)<0.564-11\cdot0.0513827=-0.0012097.
$$

Thus [some block applies](proof/LowTry1760Schedule.lean). The [graph theorem](proof/LowTry1760Closed.lean) now uses the extension argument to contradict the counterexample. The [symmetric formulation](proof/LowTry1760Uniform.lean) yields the result for [colourings on increasing pairs](proof/LowTry1760Match.lean) by ordering the endpoints of each edge. The diagonal is irrelevant. A missing colour leaves at most $r-1$ labels on the selected vertices. The same file proves that the least admissible cutoff exists and is at most 1,760.

[Source attribution and changes](NOTICE.md) · [Replay instructions](README.md)
