# C_47a Lower Bound Record (v2): C_47a > 1.7075298492477

Exact zero-float computer-assisted lower bound for the weak-type $(1,1)$ constant $C_{47} = c_2$ of the centered 2D Hardy-Littlewood maximal operator over axis-parallel squares.

## Summary & Comparison

| Record | Bound | Delta vs Previous | Atoms | Witness Boxes |
| ------ | ----- | ----------------- | ----- | ------------- |
| [Kawane47a2026] | `> 1.707175791470*` | baseline | 4,682 | 23,275 |
| [NW2026-47a] | `> 1.7072190420678*` | `+4.325e-5` | 4,682 | 27,300 |
| [Tir2026-47a] | `> 1.7072212612888*` | `+2.219e-6` | 4,682 | 27,736 |
| [NW2026-47ab] | `> 1.7072217314901*` | `+4.702e-7` | 4,682 | 28,149 |
| **This record (C_47a_v2)** | **`> 1.7075298492477`** | **`+3.081177576e-4`** | **4,682** | **29,168** |

## Exact Certified Quantities

- **Grid scales:** $D = 10^{14}$ (coordinates), $D_M = 10^{12}$ (masses), $Q_{\text{scale}} = D^2 / D_M = 10^{16}$.
- **Fundamental period cell:**
  - $P_x = 328869436759599 / 10^{14} \approx 3.28869436759599$
  - $P_y = 274663140534910 / 10^{14} \approx 2.74663140534910$
- **Total cell mass:** $M = 5286957539871 / 10^{12} \approx 5.286957539871$ across $4,682$ positive rational point masses.
- **Exact union area (two-direction sweep agreement `area_x == area_y`):**
  - $A_{\text{grid}} = 90276378110351433042428805592$ (in units of $1/D^2 = 10^{-28}$).
- **Exact periodic ratio:**
  $$q = \frac{11284547263793929130303600699}{6608696924838750000000000000} = 1.70752984924774233287\ldots$$
- **Finite $L^1(\mathbb{R}^2)$ truncation and smearing (Tomar Lemma 6.2 / Lin):**
  - $R_{\max} = 278483335959416 / 10^{14}$
  - Minimum strict mass slack: $\delta_{\min} = 139905756 / 10^{28}$
  - Period tiling $N = 10^{16}$, boundary margin $h = 2$ ($h \min(P_x, P_y) = 549326281069820 / 10^{14} > R_{\max}$), smearing radius $\varepsilon = 10^{-30}$ ($4(2 R_{\max} + 1)\varepsilon < \delta_{\min}$).
  - Exact finite ratio:
    $$q \left(1 - \frac{4}{10^{16}}\right)^2 = 1.70752984924774096685\ldots > \frac{17075298492477}{10^{13}} = 1.7075298492477.$$

## Method

Starting from the 4,682-atom periodic configuration of [Kawane47a2026] and the 27,736 witness boxes of [Tir2026-47a], we ran iterative rounds of:
1. Exact uncovered-hole witness harvesting (computing exact $M_2\mu$ at uncovered strip centers via $\ell_\infty$ distance sorting).
2. Exact analytical gradient ascent (Adam) on all 4,682 atom masses $m_i$ using the exact exposed-edge perimeter weights $w_k = (L_k^{\text{left}} + L_k^{\text{right}} + L_k^{\text{bot}} + L_k^{\text{top}}) / (8 r_k)$ accumulated via a 2D range-add Fenwick sweep.
3. Anisotropic coordinate scaling $(s_x, s_y)$ keeping masses fixed.
4. Exact integer quantization to $D = 10^{14}$, $D_M = 10^{12}$, tightening all witness boxes to exact periodic atom coordinates, and deduplication.

## Verification & Checksums

- `c47a_v2_certificate.json` SHA-256: `1996b9ef5ccf1092dceb7dcd6071661e0321e9eabff59aade3646b4b28567f9f`
- `verify_c47a_v2.py` SHA-256: `d5fb10268df60a4882b58d6b22018d907271c8b992230db45598d72679b12819`

Run the standalone pure-stdlib zero-float verifier (~2.0s, 0 AST float literals/calls, 0 asserts, 8/8 planted-error negative controls rejected):

```bash
python3 -W error verify_c47a_v2.py
```
