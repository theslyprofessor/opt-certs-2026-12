# C_83a: The Wirsing Constant (604-Digit Zero-Float Certified Enclosure)

## Result Summary

- **Constant**: $C_{83} = |\lambda_2|$, the modulus of the subdominant eigenvalue of the Gauss-Kuzmin-Wirsing (GKW) transfer operator on $[0, 1]$.
- **Previous live record (`[GuptaC832026]`)**: 344 certified digits (349-decimal endpoints, 343 shared digits, width $81898 \cdot 10^{-349} \approx 8.19 \times 10^{-345}$).
- **Previous open PR (`#1104`, `[Tir2026-83a]`)**: 355 certified digits (360-decimal endpoints, 355 shared digits, width $47725 \cdot 10^{-360} \approx 4.77 \times 10^{-356}$).
- **New certified enclosure (`C_83a_v2`)**: **604 shared certified decimal digits** (610-decimal outward-rounded endpoints, width $159039 \cdot 10^{-610} < 1.60 \times 10^{-605}$).
- **Strict improvement**:
  - Strictly nested inside `[GuptaC832026]` on both sides, reducing the enclosure width by a factor of **$> 10^{260}\times$** (+260 certified digits).
  - Strictly nested inside open PR `#1104` on both sides, reducing the enclosure width by a factor of **$> 10^{249}\times$** (+249 certified digits).

### Certified Endpoints (610 decimal digits each)

Shared first 604 decimal digits:

```text
0.30366300289873265859744812190155623311087735225365
  78951882454814672269952942469109843408119343636368
  11098272263710616938474614859745801316065265381818
  23787913244613989647642974095044629375949048702977
  28772511058335175922044472408659119650778105589295
  79186714752925653642591844121784234492057255294269
  10040657788006767324303643964013896927671340737822
  86711534915435462112848419717968616143405897758499
  10883150855441132114726744751359199277890841650339
  30626951545887882271890169391267356789089140566774
  66393309442112916016001570809341225012383657826987
  94276933974109683384661483509838944237508606311656
  8616
```

Followed by:
- **Lower bound (610d floor)**: `387914`
- **Upper bound (610d ceil)**: `546953`
- **Width**: `159039 * 10^-610`

## Mathematical Proof

### 1. Wirsing's Positive Operator and Collatz-Wielandt Bracketing

Define Wirsing's positive linear operator $V : C([0,1]) \to C([0,1])$ by
$$(Vh)(x) = \sum_{k=1}^\infty \left[ \frac{1+x}{(x+k)^3 (x+k+1)} h\!\left(\frac{1}{x+k}\right) + \frac{k}{(x+k+1)^2} \int_{\frac{1}{x+k+1}}^{\frac{1}{x+k}} h(t)\,dt \right].$$
As established in Wirsing (1974) and unconditionally extended to the $H^\infty(D(1, r))$ ($3/2 \le r < (1+\sqrt{5})/2$) and $H^2(D(1, 1))$ realizations in `[GuptaC832026]`, if $h \in C([0,1])$ satisfies
$$h(x) \ge h_{\min} > 0 \quad (x \in [0, 1]), \qquad \sup_{x \in [0, 1]} |(Vh)(x) - \mu_0 h(x)| \le \varepsilon,$$
and the resulting Collatz-Wielandt endpoints
$$c_- := \mu_0 - \frac{\varepsilon}{h_{\min}}, \qquad c_+ := \mu_0 + \frac{\varepsilon}{h_{\min}}$$
satisfy $0 < c_- \le c_+ < 1$, then $c_- h \le Vh \le c_+ h$ pointwise on $[0, 1]$, and unconditionally $c_- \le C_{83} \le c_+$.

### 2. Exact Dyadic Chebyshev Witness (`witness_c83a_v2.json`)

Setting $u = 2x - 1 = 2y \in [-1, 1]$ (with $y = x - 1/2 \in [-1/2, 1/2]$), the witness is an exact dyadic polynomial in the Chebyshev basis of degree $D - 1 = 749$:
$$h(x) = 2^{-B} \sum_{k=0}^{D-1} \hat{a}_k T_k(2x - 1), \qquad \mu_0 = M_0 \cdot 2^{-B},$$
with $D = 750$, $B = 2080$, and exact integers $\hat{a}_k, M_0 \in \mathbb{Z}$.

Because the nearest singularity of the true eigenfunction of $V$ lies at $x = -1$ ($u = -3$), the Chebyshev coefficients decay at the Bernstein-ellipse rate $(3 + 2\sqrt{2})^{-k} \approx 5.828^{-k}$ (empirically $\approx 0.805$ decimal digits per degree), yielding $\approx 605$ digits at degree $749$, compared to $3^{-k}$ ($0.477$ digits per degree) for Taylor truncation around $x = 1/2$.

### 3. Zero-Float Positivity Certification

Splitting $h$ into its degree-19 head ($K_0 = 20$) and tail ($k \ge 20$), and using $|T_k(u)| \le 1$ on $[-1, 1]$,
$$h(x) \ge 2^{-B} \left( \min_{u \in [-1, 1]} \sum_{k=0}^{19} \hat{a}_k T_k(u) - \sum_{k=20}^{D-1} |\hat{a}_k| \right).$$
The degree-19 head is converted exactly (zero rounding error) to monomials in $u$ via $T_{k+1}(u) = 2u T_k(u) - T_{k-1}(u)$ and lower-bounded via exact integer interval Horner evaluation across 64 dyadic subintervals of $[-1, 1]$. Subtracting the exact integer tail $\sum_{k=20}^{D-1} |\hat{a}_k|$ certifies
$$\min_{x \in [0, 1]} h(x) \ge 0.547330 > 0.$$

### 4. Exact Hurwitz-Zeta Taylor Expansion and Block Kronecker Convolution

Using the exact integer recurrence $T_{k+1}^*(x) = (4x - 2) T_k^*(x) - T_{k-1}^*(x)$ for $T_k^*(x) = T_k(2x-1)$, we compute the exact integer monomial coefficients $a_x[n]$ of $h(x) = 2^{-B} \sum_{n=0}^{D-1} a_x[n] x^n$ with zero rounding error. Setting $b_m = a_x[m-1]/m$ so that $\int_0^x h(t)\,dt = 2^{-B} \sum_{m=1}^D b_m x^m$, the telescoping backward recurrence $c_j = -b_{j-1} - c_{j+1}$ ($j = D+1, \dots, 2$, $c_{D+2} = c_{D+3} = 0$) and $P_j = c_j - \frac{3}{2}(j-1) c_{j-1}$ yield the exact Hurwitz-zeta representation
$$(Vh)(1/2 + y) = 2^{-B} \sum_{j=2}^{D+2} \left( P_j - y (j-1) c_{j-1} \right) \zeta(j, 3/2 + y).$$
Expanding $\zeta(j, 3/2 + y)$ in powers of $u = 2y$, defining $\tilde{P}_j = P_j (2/3)^j$, $\tilde{c}_j = c_j (2/3)^j$, and $Z_s = (3/2)^s \zeta(s, 3/2)$, and shifting the second sum by $j' = j - 1$ using $\binom{j'+r-1}{r-1} = \frac{r}{j'} \binom{j'+r-1}{r}$ gives the exact Taylor coefficients $d_r = [u^r](Vh)(1/2 + u/2)$:
$$d_r = \frac{(-1)^r}{3^r} \left[ \sum_{j=2}^{D+2} \tilde{P}_j \binom{j+r-1}{r} Z_{j+r} + r \sum_{j=2}^{D+1} \tilde{c}_j \binom{j+r-1}{r} Z_{j+r} \right].$$

Working in integer ball arithmetic at $B_{\text{work}} = B + G = 2780$ bits ($G = 700$), the verifier:
1. Computes certified balls $(Z_{\text{mid}}[s], Z_{\text{err}}[s])$ for $2 \le s \le D + R + 4$ via completely monotonic Euler-Maclaurin remainder bounds ($s < 900$) and integral tail bounds ($s \ge 900$).
2. Evaluates $d_0, \dots, d_{R-1}$ ($R = 2048$) via **block Kronecker Hankel-binomial convolution** ($L = 256$): on each block $(j_0, r_0)$ with $\delta = j - j_0$, $\rho = r - r_0$, $s_{\text{ref}} = j_0 + r_0$,
   $$\binom{s_{\text{ref}} + \delta + \rho - 1}{r_0 + \rho} = \frac{\binom{s_{\text{ref}} - 1}{r_0}}{(r_0 + 1)^{\overline{\rho}}} \cdot \frac{s_{\text{ref}}^{\overline{\delta + \rho}}}{j_0^{\overline{\delta}}}.$$
   With gauge shift $g = \lfloor \log_2(s_{\text{ref}} + (L_j + L_r)/2) \rfloor$ and minimal non-negative padding shifts $s_A, s_B$, the rounded sequences $A[\delta] = \lfloor U[j_0 + \delta] 2^{g\delta + s_A} / j_0^{\overline{\delta}} \rfloor$ and $B[m] = \lfloor s_{\text{ref}}^{\overline{m}} Z_{\text{mid}}[s_{\text{ref}} + m] 2^{s_B - g m} \rfloor$ are convolved exactly in a single CPython integer multiplication per sequence via offset Kronecker packing, with explicit per-block rounding bound $E_{\text{blk}} = L_j \max_m B[m] + \sum_\delta |A[\delta]| + L_j$ added into $d_{\text{err}}[r]$.

### 5. Exact Monomial-to-Chebyshev Conversion (Unit $\ell^1$ Operator Norm)

To evaluate $\sup_{u \in [-1, 1]} \left| \sum_{r=0}^{R-1} d_r u^r - \mu_0 h(u) \right|$ without the exponential penalty of the monomial $\ell^1$ norm, we convert $P(u) = \sum_{r=0}^{R-1} d_{\text{mid}}[r] u^r$ to the Chebyshev basis $\sum_{k=0}^{R-1} \hat{d}_k T_k(u)$ via divide-and-conquer $P(u) = P_0(u) + u^m P_1(u)$ using exact integer numerators of $2^m u^m$ and Kronecker Chebyshev multiplication ($T_i T_j = \frac{1}{2}(T_{i+j} + T_{|i-j|})$). Since the change of basis $u^r \mapsto \sum_{j=0}^{\lfloor r/2 \rfloor} 2^{-r} (2 - \delta_{r-2j, 0}) \binom{r}{j} T_{r-2j}(u)$ has non-negative coefficients summing to $1$, its $\ell^1$ operator norm is exactly $1$, and multiplication by $u^m$ preserves $\ell^1$ error. Therefore
$$\sup_{u \in [-1, 1]} \left| \sum_{r=0}^{R-1} d_r u^r - \mu_0 h(u) \right| \le \sum_{k=0}^{R-1} |\hat{d}_{\text{mid}}[k] - \mu_0 \hat{a}_k| + \sum_{r=0}^{R-1} d_{\text{err}}[r] + E_{\text{cheb\_round}},$$
where $E_{\text{cheb\_round}}$ tracks every right-shift rounding across the recursion tree.

### 6. Elementary Bernstein-Ellipse Cauchy Tail Bound

For $z$ on the circle $|z - 1/2| = 1$ (so $|u| = |2z - 1| = 2$):
- For $k = 1$, $w = 1/(z + 1)$ maps $|z - 1/2| = 1$ onto the circle with diameter $[2/5, 2]$, so $u_w = 2w - 1 = x + iy$ lies on the circle $(x - 7/5)^2 + y^2 = (8/5)^2$ ($x \in [-1/5, 3]$). Since $y^2 = (3 - x)(x + 1/5)$,
  $$\frac{x^2}{9} + \frac{y^2}{8} = 1 - \frac{(3 - x)(111 - 5x)}{360} \le 1.$$
  Hence $u_w$ lies inside the closed Bernstein ellipse $E_\rho$ with semi-axes $a = 3, b = 2\sqrt{2}$ and parameter $\rho = 3 + 2\sqrt{2} < 6$.
- For $k \ge 2$, $|z + k| \ge k - 1/2 \ge 3/2$, so $|w| \le 2/3$ and $|u_w| \le 7/3 < 2\sqrt{2}$, strictly inside $E_\rho$.
- By convexity of $E_\rho$, the straight-line integration segments between $2/(z+k+1) - 1$ and $2/(z+k) - 1$ also lie in $E_\rho$.
- On $E_\rho$, $|T_n(u_w)| \le \frac{1}{2}(\rho^n + \rho^{-n}) \le \rho^n < 6^n$, so $|h(w)| \le H_{\max} := 2^{-B} \sum_{n=0}^{D-1} |\hat{a}_n| 6^n$.
- Estimating the series for $V$ on $|z - 1/2| = 1$ using $|1 + z| \le 5/2$, $|z + k| \ge k - 1/2$, and $|z + k + 1| \ge k + 1/2$:
  $$|(Vh)(z)| \le H_{\max} \left( \frac{5}{2} \sum_{k=1}^\infty \frac{1}{(k - 1/2)^3 (k + 1/2)} + \sum_{k=1}^\infty \frac{k}{(k + 1/2)^3 (k - 1/2)} \right) < (13.75 + 0.85) H_{\max} < 15 H_{\max}.$$
- By Cauchy's inequality on $|u| = 2$, $|d_r| \le 15 H_{\max} 2^{-r}$, whence for all $u \in [-1, 1]$,
  $$\left| \sum_{r=R}^\infty d_r u^r \right| \le 15 H_{\max} \sum_{r=R}^\infty 2^{-r} = 30 H_{\max} 2^{-R} \le 32 H_{\max} 2^{-R}.$$

## Verification

```bash
python3 -W error verify_c83a_v2.py
```

- Pure Python 3 standard library (`fractions`, `json`, `math`, `os`, `time`).
- AST-audited: 0 floating-point literals, 0 `float` references/calls, 0 `/` true divisions, 0 `assert` statements.
- Exits `0` with `0` warnings under `python3 -W error` in ~14.3 seconds.
- Rejects `7/7` planted-error negative controls (non-positive $h$, shifted $\mu_0$, corrupted $\hat{a}_4$, truncated $R = 800$, corrupted $Z_{\text{mid}}[2]$, negated $\mu_0$, and over-tight claimed enclosure).
- File hashes:
  - `verify_c83a_v2.py` (34,194 bytes): SHA-256 `95622bf23151efa235cd70f593a3988be2f71b3539cc9f0278d822f84d8665ac`
  - `witness_c83a_v2.json` (244,359 bytes): SHA-256 `7fa17b48c25508401b53b9a87c56d21a3db7460cc792905468fb1d01effef659`
