# Upper Bound Record for C_89a (Ramsey Multiplicity Constant of K_4) - v2

## Result

We certify a strict upper bound improvement on the $K_4$ Ramsey multiplicity constant $C_{89a}$:

$$
C_{89a} \le \frac{84244292985219414918181302340988376974724009230196891418609249527678995219}{2795207803593693039376088484450369386250131442852268181158522709542025822208}
$$

- **Exact decimal expansion:** `0.03013883006369319343... < 0.0301388300636932`

### Comparison

| Bound | Decimal Value | Our Margin |
| ----- | ------------- | ---------- |
| Live `[Du2026-89a]` (`0.0301388301229196*`) | `0.03013883012291950177...` | `-5.9226308338e-11` |
| Prior PR #1067 (1-bit sign-split, 15,360 blocks) | `0.03013883007553985460...` | `-1.1846661165e-11` |
| Open PR #1064 (`0.0301388300755015873*`) | `0.03013883007550158730...` | `-1.180839386...e-11` |
| **This record (3-bit Walsh-Hadamard, 61,440 blocks)** | **`0.03013883006369319343...`** | **Best** |

## Construction

Starting from the unequal-weight $m = 7{,}680$-block symmetric step-graphon $W^{(m)}$ of `[Du2026-89a]` ($n = 192$ coarse groups $\times q = 40$ sub-blocks, denominator $D = 2^{24} = 16{,}777{,}216$, total integer weight $W_{\mathrm{tot}} = 503{,}316{,}504$), we construct a $8m = 61{,}440$-block unequal-weight symmetric step-graphon $W^{(8m)}$ via a **3-bit (8-way) balanced Walsh-Hadamard split**:

- Each block $i \in \{0, \dots, m-1\}$ of weight $w_i$ is split into 8 sub-blocks $(i, s)$ for $s \in \mathbb{F}_2^3 = \{0, \dots, 7\}$, each of weight $w_i / 8$.
- For each pair of blocks $(i, j)$ and offsets $s, t \in \{0, \dots, 7\}$, the red edge probability is
  $$W^{(8m)}_{(i,s),(j,t)} = P_{ij} + \sum_{c=1}^{7} \chi_c(s \oplus t) \, d^{(c)}_{ij},$$
  where $\chi_c(k) = (-1)^{\mathrm{popcount}(c \,\&\, k)}$ are the 7 nontrivial Walsh characters on $\mathbb{F}_2^3$, $d^{(c)}_{ij} = d^{\mathrm{int}, c}_{ij} / D$ is symmetric and zero on the diagonal, and every sub-block entry satisfies $0 \le P^{\mathrm{int}}_{ij} + \sum_{c=1}^{7} \chi_c(k) d^{\mathrm{int}, c}_{ij} \le D$ for all $k \in \{0, \dots, 7\}$ so every entry of $W^{(8m)}$ is an exact integer multiple of $1/D$ in $[0, 1]$.

Under this balanced Walsh-Hadamard split, averaging over $(s_1, s_2, s_3, s_4) \in (\mathbb{F}_2^3)^4$ eliminates all subgraphs with any degree-1 vertex and yields the exact algebraic identity:

$$
c_4(W^{(8m)}) - c_4(W^{(m)}) = \frac{N_3 + N_4 + N_5 + N_6}{W_{\mathrm{tot}}^4 D^6},
$$

where:
- $N_3 = \sum_{c=1}^{7} N_3^{\mathrm{1-bit}}(d^{(c)})$ (triangles carrying a single character $c$),
- $N_4 = \sum_{c=1}^{7} N_4^{\mathrm{1-bit}}(d^{(c)})$ (4-cycles, 2-paths, and single edges carrying a single character $c$),
- $N_5$ sums over $K_4 - e$ diamonds (both distinct $v_1 \ne v_2$ and degenerate $v_1 = v_2$) with character assignments $(a, a, b, b, a \oplus b)$ for all $42$ ordered pairs $a \ne b \in \{1, \dots, 7\}$,
- $N_6$ sums over $K_4$ cliques with all $210$ valid XOR-closed 6-character assignments.

Using 7 orthogonal Walsh characters simultaneously unlocks multi-character amplitudes on extreme-probability edges ($P_{ij} < 1/4$ or $P_{ij} > 3/4$, increasing $|N_3|$ from `5.47e-11` to `6.42e-11`) while letting adjacent triangles use orthogonal characters to suppress 4-cycle collisions (cutting $N_4$ from `+7.34e-12` down to `+5.09e-12`).

Spectral projected gradient (Barzilai-Borwein with exact projection onto $\{x \in [-P, 1-P]^8 : \sum_k x_k = 0\}$) over all $52{,}547$ triangle-participating interior edges, followed by exact integer quantization to $D = 2^{24}$, yields `52,542` nonzero edges (`27,641` active triangles, `884,202` active distinct-vertex 4-cycles, `352,669` active distinct diamonds, `129` active $K_4$'s) with:
- $N_3 = -91925115248532179703635262505134671574129559565948928103261244633184$
- $N_4 = +7280328249071688223170689472443003807041720741787902882909760315328$
- $N_5 = -116729894215201089878559170507186393189239515068120790812469240480$
- $N_6 = -801155993445318139388820305097069170071661761460253396166560$
- $N_3 + N_4 + N_5 + N_6 = -84761517694831686015661271592019159257346248410890907471417349724896$

## Verification

Run the standalone, zero-dependency, zero-float Python 3 stdlib verifier:

```bash
python3 -W error verify_c89a_v2.py
```

The verifier completes in ~4.1s with exit code 0 and zero warnings, checking:
1. AST zero-float self-audit of `verify_c89a_v2.py` (0 float literals, 0 `float()` calls, 0 `/` true divisions).
2. Base `[Du2026-89a]` certificate SHA-256 (`e4d5bdc7354c459ba86031847f290802dabd7769ef77b91ee63004b6ac0e8222`), schema, reciprocity, positive weights, and transpose symmetry.
3. 3/3 exact $O((8m)^4)$ brute-force `Fraction` equivalence self-tests of $c_4(W^{(8m)}) - c_4(W^{(m)}) = (N_3 + N_4 + N_5 + N_6) / (W_{\mathrm{tot}}^4 D^6)$ across unequal-weight synthetic graphons covering all contraction branches.
4. Exact integer computation of $N_3, N_4, N_5, N_6$ over all `52,542` sparse 7-amplitude edges, verifying feasibility of all 8 sub-block offsets in $[0, D]$ and exact equality with the 74/76-digit reduced rational.
5. Strict rational improvement over `[Du2026-89a]`, PR #1067, PR #1064, and `301388300636932 / 10^16`.
6. 8/8 planted negative controls rejected (out-of-bounds amplitude, diagonal self-loop, duplicate edge, global sign flip, tampered numerator, too-tight decimal target, tampered base SHA-256, broken base symmetry).

## Files and SHA-256

- `verify_c89a_v2.py`: `d26869e6a3e23cdce1078231dd3da0b676a3ce3eea853bd84d1f0fef9607211d`
- `walsh3_amplitudes.json.gz`: `980a0e5db6f6157e60508fccc8e8a3db6ccf3f133c10d8948f567d96d1a7fb89`
- `base_du2026_cert.json.gz`: `e4d5bdc7354c459ba86031847f290802dabd7769ef77b91ee63004b6ac0e8222`
- `README.md`: This summary.
