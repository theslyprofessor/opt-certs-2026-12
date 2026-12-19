# Lower bounds for the signed autoconvolution constant

The strongest explicit result is $C_{1d}\ge 4/3+1.08\times10^{-10}$ using Tomar’s finite certificate. [Quantitative transfer proof](#quantitative-transfer-from-the-published-nested-certificate). The independent adaptive-contour calculation below proves $32/25$ from scratch.

## Scope and prior work

Let $I=[-1/2,1/2]$. For any real integrable $f$ supported on $I/2$, the argument below bounds the essential supremum of $|f*f|$ divided by $(\int f)^2$. The zero-integral case is immediate. Divide $f$ by its nonzero integral, so that $g=f*f$ is supported on $I$ and has integral one by Fubini. If its essential supremum is infinite the result follows at once.

Tejasvi Singh Tomar already proves $C_{1d}\ge 4/3$, even with the one-sided essential supremum of $g$. The comparison with 1.152 from PR 270 understates the published benchmark. Tomar also uses auxiliary contours and gives a numerical estimate of 1.2039 for the two-sided single-contour limit. [Theorem 1.3 and Section 6](https://hexagonmath.org/pdf/2611.00395v1) · [author's repository](https://github.com/tejasvi/autocorrelation-lower-bounds/tree/v13) · [PR 270](https://github.com/teorth/optimizationproblems/pull/270).

## The topological test

Use $G(z)=\int_I g(t)e^{-2\pi izt}dt$. Compact support permits differentiation under the integral on every bounded complex set, and Fubini gives $G=F^2$ where $F$ is the entire Fourier transform of $f$. For a real function the symmetry is $G(-\bar z)=\overline{G(z)}$. Reflection of the *function* is admissible and reverses its first moment. Neither verifier assumes an individual $g$ is even.

For a closed loop in the punctured plane, choose its argument continuously along its parameter interval. The total increment is an integer multiple of $2\pi$, independent of the starting argument. The integer is constant in any continuous deformation through loops avoiding zero, by continuity and integrality (subdivide into neighborhoods admitting a continuous argument). Squaring doubles it. The argument principle for an entire function nonzero on a simple positively oriented contour counts its interior zeros with multiplicity. Indeed, factor out the finitely many enclosed zeros, each linear factor contributes one turn, and the remaining zero-free analytic factor has zero increment by the logarithmic derivative integral. For the adaptive-loop proof, doubling of winding alone suffices.

Write $S(z)=\sin(\pi z)/(\pi z)$, with the removable value 1 at zero. The zeros are exactly the nonzero integers, all simple.

## One contour and the bathtub inequality

Put $K_M=\{h:I\to[-M,M],\ \int h=1\}$. If $g\in K_M$, the entire real linear homotopy from the constant density 1 to $g$ stays in $K_M$. At $z=x+iy$ take the real weight
$$
 w(t)=e^{2\pi y t}(u\cos(2\pi x t)+v\sin(2\pi x t)).
$$
Its integral against $h$ is the real part of a fixed complex multiple of the transform of $h$. For every real threshold $l$,
$$
 \int h w=l+\int h(w-l)\le l+M\int |w-l|.
$$
This upper bound is sharp after minimization in $l$. Take $h=M$ above a quantile of $w$ and $h=-M$ below it, filling the level set as needed to make $\int h=1$. Only the displayed inequality is needed for the proof.

The polygon in `results/contour.json` has rational endpoints, unit rational projections and rational thresholds. Both checkers prove that every edge has a strictly negative upper bound, so no homotopy transform vanishes there. They check that the polygon winds once around 1 and stays in $0<\Re z<2$. The winding of $S$ is one, contrary to $G=F^2$. This certifies $M=12039/10000$.

For a twice differentiable real or complex function on an interval of length $h$, linear interpolation differs from the function by at most $h^2\sup |u''|/8$. This follows by integrating the second derivative against the interpolation error kernel, whose absolute integral at parameter $s$ is $h^2s(1-s)/2$. Convexity of the absolute value then bounds the absolute value between endpoint measurements. On a contour segment with difference $d$ and maximum imaginary magnitude $Y$, the projection's second derivative in the segment parameter is at most $|(u,v)|\pi^2 |d|^2e^{\pi Y}$. In $t$, a valid bound is $|(u,v)|(2\pi|z|)^2 e^{\pi |y|}$. The Arb checker uses the two interpolation errors and a trapezoid upper bound. The mpmath checker integrates the absolute value of an affine Taylor approximation around each cell midpoint. If its center has absolute value $c$ and its endpoint displacement has magnitude $b$, the cell mean is $c$ for $c\ge b$ and $(c^2+b^2)/(2b)$ for $b>c$. The remaining mean error is bounded by $\sup|w''|h^2/24$ for full cell width $h$. Both methods cover the continuum in both variables. Arb uses rational segment intersection and a crossing count. The second checker verifies that rays from 1 through successive vertices turn strictly forward by less than a half-turn and cover one full turn, so the radial fan is simple.

## A global obstruction for the single-contour method

At $M_b=30099/25000=1.20396$ the union of the possible transform zeros of $K_{M_b}$ contains a path from every nonzero integer to infinity. Consequently every closed contour avoiding that union has winding zero around each sinc zero. This also rules out using a different reference in the same convex class. All its nonvanishing boundary transforms have the same winding as $S$.

For $0\le u\le1$ put $z=1+u+iH\sin(\pi u)$, $H=293/1000$, and $w=8471/100000$. Use
$$
 h(t)=\frac{1-(d/w){\bf1}_{[c-w/2,c+w/2]}(t)}{1-d}.
$$
Choose $c$ so that $S(z)/S(wz)$ has argument $-2\pi c\Re z$ modulo $2\pi$, and put $d=|S(z)/S(wz)|e^{-2\pi c\Im z}$. Then the transform is zero by direct integration. At the endpoints take $d=0$. The interval checkers prove $0\le d<2w$, $1/(1-d)<M_b$, and that the interval fits inside $I$. This proves the cap and normalization exactly.

For the branch of the argument write $B=-S(z)/S(wz)$ and take $c=(\pi-\arg B)/(2\pi\Re z)$. The Arb checker removes the simple endpoint factors by dividing $B$ by $u$ or $1-u$, proving the real part of the quotient positive on each box. The second checker uses $y=H\sin(\pi u)$ and the identity
$$
 B=w\sin(\pi u)\frac{\cosh(\pi y)+i\pi H\cos(\pi u)\operatorname{sinhc}(\pi y)}
 {\sin(\pi w\Re z)\cosh(\pi wy)+i\cos(\pi w\Re z)\sinh(\pi wy)}.
$$
Here $\operatorname{sinhc}(b)=\sinh(b)/b$ with value 1 at zero. For $|b|<1$ its series through degree ten has remainder between 0 and $2b^{12}/13!$, by summing the positive tail geometrically. Both real parts in this quotient are positive, and the difference of their principal arguments defines the continuous required branch. Nonnegativity of $d$ follows from its definition.

For real $x\ge2$ take $w=1/(3x)$, $d=|S(x)|/S(1/3)=2|\sin(\pi x)|/(3\sqrt3\,x)$, and take $c=0$ when $S(x)\ge0$, $c=1/(2x)$ otherwise. Then $d/w\le2/\sqrt3<2$. On $[2,7/3]$, $d\le1/6$ since $|\sin\pi x|\le\sqrt3/2$. Beyond $7/3$, $d\le2/(7\sqrt3)<1/6$. These functions obey the cap $6/5$. This joins the curved bridge to the positive real ray, and the Fourier symmetry supplies a path for the negative integers. The zero locations themselves vary continuously, which is all the obstruction requires.

The same construction survives every inequality $\int h(t)e^{at}dt\ge0$, $a\in\mathbb R$. If $d\le w$, the density is nonnegative. Otherwise the two bridge checkers prove $|c|+3w/2<1/2$, so an adjacent copy of the notch fits on either side. The real-ray construction satisfies the weak form of that bound. Choose the adjacent interval on the side where $e^{at}$ is larger. Its integral compensates for the entire negative part on the notch since $d/w\le2$. Nonnegative mixtures of these exponentials give the same obstruction, by integration. For an actual autoconvolution the inequality follows independently from $\int g e^{at}=(\int f e^{ax})^2$. No classification of all possible PSD kernels is needed here.

For finite polynomial and trigonometric kernels one can check the PSD question algebraically. If $P(t)=\sum_{k=0}^n p_k t^k$ with $p_n\ne0$, its Hankel coefficient matrix in the basis $1,x,\ldots,x^n$ has entry $\binom{i+j}{i}p_{i+j}$ (zero above the available degree). Evaluations in any interval span the coefficient space by the Vandermonde determinant, so a PSD kernel requires a PSD coefficient matrix. When $n>0$ its $(n,n)$ entry is zero and its $(n,0)$ entry is nonzero, impossible in a PSD matrix. A real finite trigonometric polynomial, expressed in the independent functions $1,\cos(\omega x),\sin(\omega x)$ for distinct positive frequencies, has a separate block $\left(\begin{smallmatrix}a&b\\ b&-a\end{smallmatrix}\right)$ for each pair of sine and cosine coefficients. A PSD block forces both coefficients to vanish. Linear independence follows from the Vandermonde determinant of the derivatives of the complex exponentials at any interior point. Thus the pure polynomial and finite trigonometric PSD tests add only nonnegative constants.

## Multiple contours from a common positive measure

Suppose that $|g|\le M$. Write $\mu=(M-g)dt/(M-1)$. This is a probability measure on $I$ with density at most $2M/(M-1)$. Put $c_M=M/(M-1)$. The field
$$
 V(z)=\int e^{-2\pi izt}d\mu(t)-c_M S(z)=-G(z)/(M-1)
$$
has even winding on any loop where it is nonzero. By reflecting $f$ if needed, assume $\int t\,d\mu\ge0$. This operation preserves all original hypotheses.

In the adaptive certificates each node specifies a closed rational polygon $z_0,\ldots,z_L=z_0$ and a second closed rational polygon $H_0,\ldots,H_L=H_0$ in the value plane. The latter avoids zero and has odd winding. It defines a piecewise affine reference field on the parameter loop. No assumption that it extends analytically to the interior is needed. If $V$ vanishes on the loop, pick such a point. Otherwise its winding is even. Straight-line interpolation from $H$ to $V$ must then hit zero. In either case some edge contains a point where $V=-bH$ for some $b\ge0$.

For that edge, every stored or geometrically derived normal $v$ with $\Re(vH_j)\le0, \Re(vH_{j+1})\le0$ therefore satisfies $\Re(vV(z))\ge0$ at the same point. Compute these normals using the two endpoint directions and their perpendiculars, with the sign selected by their determinant. Their common scale in the files is $1/20000$. Both checkers verify the signs at both endpoints for every normal.

Use $J$ equally spaced vertices $t_j$ on $I$, with grid step $h=1/(J-1)$, and their nonnegative piecewise-linear hat functions $\psi_j$. They sum to one and reproduce $t$ exactly. Thus $m_j=\int\psi_j\,d\mu$ sum to one, $\sum t_jm_j\ge0$, and $0\le m_j\le 2c_M h$ in the interior, half that at the two endpoints.

For each normal, construct an upper row $A_j$ so that every $z$ on the edge satisfies
$$
 \Re(vV(z))\le \sum_j A_j m_j .
$$
For the endpoint nodal values use $\Re[v(e^{-2\pi izt_j}-c_M S(z))]$. Bound their linear interpolation error in $z$ and $t$ as follows. On the neighboring hat support let $T=\max |t|$, $E=\max e^{2\pi t\Im z}$, $Y=\max|\Im z|$, $Z=\max|z|$. All maxima may be taken at the respective interval endpoints for these bounds. If the segment length is $s$, add
$$
 |v|\left[\frac{h^2}8(2\pi Z)^2 E+
 \frac{s^2}8\left((2\pi T)^2 E+c_M\frac{\pi^2}{3}e^{\pi Y}\right)\right]
$$
to the larger endpoint nodal value. The sinc term uses $S''=\int(-2\pi it)^2 e^{-2\pi izt}dt$ and $\int_I t^2dt=1/12$. On each grid cell the interpolation bound holds using either participating vertex's error allowance, hence also their hat-weighted mean. Integrating proves the row inequality. The checkers use directed upper rounding of each row entry. The exact sign and index tests, and all subsequent dual arithmetic, use integers or fractions.

At a node at least one edge must be hit. Its seven necessary inequalities say $Am\ge0$. Add them to the ancestor inequalities. At a leaf take the supplied nonnegative integer linear combination of those rows and of the centroid row. Its maximum under the capped probability constraints is obtained by filling the highest coefficients to capacity until mass one is exhausted. Exchanging mass between any out-of-order pair proves this formula. Both verifiers require the maximum to be *strictly negative*, a contradiction. Covering every edge proves the claim by induction on the finite tree. If multiple consecutive edges refer to one child, its row at each index is the componentwise maximum of the corresponding rows on those edges, which is necessary for their union.

The Arb replay uses 160-bit balls, exact rational polygon intersections with a ray for image winding, and checks strict convexity of each domain polygon. The independent mpmath replay computes the winding across a different ray, splits each $z$ edge in half, and uses mpmath.iv at 48 decimal places to enclose the starting exponential, geometric step and sinc. It propagates their complex Cartesian intervals over the full nodal grid by repeated block doubling. The binary64 interval operations expand each elementary result one representable number outward using NumPy nextafter. Conversion from the arbitrary-precision endpoints also rounds outward. The verifier rejects nonfinite generated bounds. Its midpoint subdivision and interpolation remainders cover all points of each edge. It fills equal half-hat parcels to check each dual exactly. Neither replay calls a solver or imports the search program or the other replay.

## Genuine signed controls

The script `src/witness.py` squares the published 819,200-cell integer polynomial with FLINT and checks every coefficient. For cell width $h$, height sum $s$ and discrete self-convolution $c$, the continuous autoconvolution is the linear interpolant with knot values $h c_j$ and zero endpoints. The ratio is therefore exactly $2N\max |c_j|/s^2$. This yields the fraction in PR 411. Its normalized square-transform identity is also tested numerically at three nonsymmetric complex points and the Laplace sign identity at two real exponents. Sixty seeded signed step functions receive the same tests. The independent lower-bound proofs use none of these numerical witness checks. [Van Horn's pinned data](https://github.com/mvanhorn/beat-alphaevolve/tree/8762e317c15136115d8a176bd8bb405a76ad0263/c1d_signed_autocorrelation) · [PR 411](https://github.com/teorth/optimizationproblems/pull/411).

The bounds in this proof require only integrability of $f$. Boundary point values and finite $L^2$ norm of an arbitrary signed $f$ are unnecessary assumptions.

## Quantitative transfer from the published nested certificate

**Claim.** With Tomar's published nested certificate of Proposition 6.12 as input,
\[
 C_{1d}\ \ge\ M=\frac{1000000000081}{750000000000}
 =\frac43+0.000000000108.
\]
The arithmetic in this extension is independently checked by two local verifiers. The upstream certificate comprises 2,048 parts. This project authenticated the common geometry against part 000 and uses the author's reported acceptance of all parts. The standalone 1.28 proof in PROOF.md has no dependency on that computation. [Tomar, Section 6 and Appendices A–B](https://hexagonmath.org/pdf/2611.00395v1) · [v13 certificate specification](https://github.com/tejasvi/autocorrelation-lower-bounds/blob/v13/signed/nested/FORMAT_NESTED.md) · [archived data](https://doi.org/10.5281/zenodo.23715661).

### What the upstream certificate supplies

Write $K_z(t)=e^{-2\pi izt}$ on $I=[-1/2,1/2]$, $S(z)=\int_I K_z(t)\,dt$ and $G_\nu=S-\widehat\nu$. The upstream measure class consists of **all positive measures of mass at most $\tau=1/4$** on $I$. The initial contour is the circle centered at $21/20$ of radius $3/5$. The auxiliary contours are ellipses, given by their exact rational parameters in the common header. There are no pinned points in this particular certificate. Its tolerance for tube conditions is $\epsilon=10^{-6}$.

Here are the precise consequences of the checked source data that we use. They follow from Definitions 6.6 and 6.11, Lemmas 6.5 and 6.10, and the proof of Proposition 6.12.

1. An initial crossing at $z_0$ means $\widehat\nu(z_0)=\sigma S(z_0)$ for a real $\sigma\ge1$. No measure of the class has such a crossing on an initial arc of type E. On an arc of type H, any measure of the class with this crossing satisfies the root node's localization at its prescribed center point, by Lemma 6.5.
2. Along a path in an H tree, a measure of the class with that initial crossing belongs to the current node set $E_N$ if it satisfies the accumulated tube constraints. A tube with chosen location $p$ and witness $\eta$ asks for $|\widehat\nu(p)-S(p)-bG_\eta(p)|\le\epsilon$ at some point of its designated arc and some $b\ge0$. Arc-split children exhaust the parent arc. Empty nodes have $E_N=\varnothing$.
3. A witness node supplies $\eta\in E_N$ and a tile with odd winding of $G_\eta$ and no boundary zero. Its arcs either have a separation or introduce a new tube in a child. At every separated point $p$, $G_\xi(p)\ne0$ for all $\xi\in\operatorname{conv} E_N$. All these trees are finite.

Merely invoking the numerical inequality $C_{1d}\ge4/3$ would not give these three properties. They are properties of the proof of that inequality.

### The transfer criterion

Normalize $\int f=1$ and suppose $|g|=|f*f|\le M$ almost everywhere. The positive measure
\[
 d\omega=(1-g/M)\,dt
\]
has density at most 2 and mass $\beta=1-1/M=\tau+\delta$. Here $G_\omega=\widehat g/M$ is an entire square up to a positive scalar. Straight-line deformation from $S$ to $G_\omega$ gives an initial crossing $\widehat\omega(z_0)=\sigma S(z_0)$ on the circle, since $S$ has one enclosed zero and the square has even winding if nonzero on the boundary. A boundary zero is the case $\sigma=1$.

We prove the following replacement property. For every possible $z_0$ and every point $z_1$ on **any** witness tile there exists a positive measure $\nu$ of mass $\tau$ with
\[
 \widehat\nu(z_0)=\widehat\omega(z_0), \qquad
 \widehat\nu(z_1)=\widehat\omega(z_1), \qquad
 |\widehat\nu(p)-\widehat\omega(p)|<\epsilon
\]
simultaneously at all points $p$ of all witness tiles. The replacement may depend on $z_1$.

To descend the tree, retain the actual initial crossing of $\omega$ and the exact locations and multipliers of every previous tube crossing of $\omega$. At an empty node, use a replacement with an arbitrary tile point for $z_1$. It lies in $E_N$, contradicting emptiness. The same argument rules out a type E initial arc using the exact initial value. At an arc split, follow the child containing the retained location. At a witness, deform the odd loop $G_\eta$ into $G_\omega$. This gives a point $z_1$ on its tile with $G_\omega(z_1)=-bG_\eta(z_1)$ for $b\ge0$, including boundary zeros. Take a fresh replacement for this $z_1$. It belongs to $E_N$ by its exact initial value and its errors at the retained points. Its *exact* value at $z_1$ puts zero on the line segment between $G_\nu(z_1)$ and $G_\eta(z_1)$. Thus $z_1$ cannot be on a separated arc. Descend through its child, retaining this new exact crossing of $\omega$. There is no terminal case for this descent in a finite tree. This proves the claim from the replacement property.

### Exponential determinants on short intervals

Let $n$ be 4 or 5. For distinct exponents $\xi_j$ and ordered distinct real nodes $s_i$, use the determinant
\[
 D_n(s;\xi)=
 \frac{\prod_{j=0}^{n-1} j!\ \det[e^{s_i\xi_j}]_{i,j=1}^n}
      {\Delta(s)\Delta(\xi)},\qquad
 \Delta(v)=\prod_{i<j}(v_j-v_i).
\]
Coincident nodes or exponents use continuous limits. In particular repeated evaluation nodes give derivative (Hermite) rows with the usual factorial normalization. The same normalization occurs in numerator and denominator of each interpolation ratio below.

There exists a probability distribution depending only on the nodes, with variables $b_1,\dots,b_n$ all in $[\min s,\max s]$, such that
\[
 D_n(s;\xi)=\mathbb E\exp\left(\sum_j \xi_j b_j\right).
\]
For completeness, divide row $i$ by $e^{\xi_n s_i}$, subtract consecutive rows bottom-up, and expand along the final column of ones. Integrating each difference over $[s_i,s_{i+1}]$ extracts the factors $\xi_j-\xi_n$. After cancellation of column signs and $\Delta(\xi)$, this gives the integral of the order $n-1$ determinant over interlacing nodes $s_i\le u_i\le s_{i+1}$, with factor $e^{\xi_n(\sum_i s_i-\sum_i u_i)}$. Iteration gives a positive volume integral with $b_j$ successive differences of level sums. Each difference is between the smallest and largest node by interlacing. Setting all exponents to zero by a limit normalizes the volume. Indeed the lowest powers $0,\ldots,n-1$ of the exponential Taylor series give $\det[e^{s_i\xi_j}]/\Delta(\xi)\to\Delta(s)/\prod_{j=0}^{n-1}j!$. Approximation by distinct nodes gives the limiting expectations and bounds for repeated nodes.

Here and below the interval has length $h$ and we may subtract its midpoint from all nodes. Translation contributes the known exponential factor $e^{c\sum\xi_j}$. For imaginary parts $b'_j$ with sum zero, put $\theta=\sum_j b'_j b_j$. Then
\[
 \mathbb E\theta^2 =
 \frac{\sum_j (b'_j)^2}{n^2-1}
 \left(\sum_i s_i^2-\frac{(\sum_i s_i)^2}{n}\right)
 \le \frac{n h^2\sum_j(b'_j)^2}{4(n^2-1)}.
\]
To verify the identity, expand $D_n(s;u b')$ through $u^2$. Besides the leading powers $0,\ldots,n-1$, total excess two comes from replacing the last degree by $n+1$ or the last two by $n-1,n$. Dividing their alternants by the ordinary Vandermonde gives respectively $h_2(v)=((\sum v)^2+\sum v^2)/2$ and $e_2(v)=((\sum v)^2-\sum v^2)/2$. These identities follow by reducing the replaced columns modulo $\prod_i(X-v_i)$. The resulting coefficient of $u^2$ is
\[
 \frac{h_2(s)h_2(b')}{n(n+1)}
 +\frac{e_2(s)e_2(b')}{n(n-1)}.
\]
Twice this coefficient gives the formula. The variance of the list $s_i$ is at most $h^2/4$, since its squared distance from the midpoint is at most $h^2/4$ termwise and its mean minimizes squared distance.

Use the four distinct exponents
\[
 \Lambda=\{-2\pi iz_0,\overline{-2\pi iz_0},
           -2\pi iz_1,\overline{-2\pi iz_1}\}.
\]
All tested frequencies have positive real part and the real-part ranges of $z_0$ and $z_1$ are disjoint. Define $R=\sum_{\Lambda}|\Re\lambda|$, $B=\sum_{\Lambda}|\Im\lambda|$, and $Q=\sum_{\Lambda}(\Im\lambda)^2$. For either $\Lambda$ or $\Lambda\cup\{0\}$ define a lower factor $c_n$ as the greater of the following numbers.
    
* $\cos(hB/2)$ when $hB/2<\pi/2$, or zero as a candidate lower bound only when the *other* candidate is positive.
* $1-e^{hR}nh^2Q/[8(n^2-1)]$.

The checkers require positivity for each determinant order. To see the bound let $A=\sum\Re(\lambda_j)b_j$ in centered coordinates. The real part of the exponential integral is $\mathbb E(e^A\cos\theta)$. The first bound uses $|\theta|\le hB/2$. The second uses $\cos\theta\ge1-\theta^2/2$ and $\mathbb E(e^A\theta^2)\le e^{hR}\mathbb E(e^A)\mathbb E(\theta^2)$. Thus $\Re D_n\ge c_n\mathbb E e^A>0$ after centering. In particular four Hermite constraints uniquely determine an interpolant from the real four-dimensional span of the conjugate-paired exponentials. The corresponding assertion holds for five functions when the constant is adjoined.

### A positive quadrature removing mass

Partition $I$ into $K$ equal cells of length $h=1/K$. $K$ may depend on the two frequency boxes. On a cell where $\omega$ has mass $m>0$, minimize the mass of a positive measure $\eta$ with the same four real exponential moments as $\omega$ on that cell. Its optimum is attained by weak compactness of positive measures of bounded mass on a compact interval. There is an optimal dual function $p$ in the real four-dimensional span such that $p\le1$ and $\int p\,d\omega=\eta(I_{\rm cell})$.

Here are details for dual attainment. The first pair spans a strictly positive function on the cell, by rotating its phase at the midpoint. The supplied parameters satisfy $h|\Im(-2\pi iz_0)|<\pi$ (checked explicitly). Thus the moment cone is closed by weak compactness for convergent moment vectors. The moment vector of $\omega$ is interior. Otherwise a supporting nonzero linear functional would give a nonnegative real analytic function of zero integral against a density positive on a set of positive Lebesgue measure. This contradicts linear independence. Equivalently the cone has full dimension and no such supporting functional exists at the given point. The minimum mass as a function of the moment vector is convex, positively homogeneous, and finite in a neighborhood of this interior point. A supporting hyperplane to its epigraph gives a subgradient there. Homogeneity makes its value equal to that subgradient applied to the vector. Testing on single point masses shows the resulting function $p$ is everywhere at most one.

The support of $\eta$ lies in the zeros of $r=1-p$. Count interior contacts twice and endpoint contacts once. The count is at most four since $r$ cannot have five zeros with multiplicities by the five-function determinant. It is at least four. Otherwise impose those contact conditions on a nonzero function in the four-dimensional span and pad at one endpoint to three Hermite conditions in total. The function has precisely the prescribed interior zeros, all even, since one additional zero or multiplicity would contradict invertibility for four conditions. After choosing its sign it has strictly positive integral against $\omega$ and zero integral against $\eta$, a contradiction. Thus the contact nodes $s_1,\ldots,s_4$, listed with their multiplicities, give four Hermite conditions at which $p$ interpolates 1.

For a test $e^{\lambda't}$ let $r_{\lambda'}$ denote its residual after Hermite interpolation at these four nodes. Expansion by the last row of the interpolating determinant gives
\[
 r_{\lambda'}(t)=
 \frac{\prod_{j=1}^4(t-s_j)\prod_{\lambda\in\Lambda}(\lambda'-\lambda)}{4!}
 \frac{D_5((s_1,\dots,s_4,t);(\Lambda,\lambda'))}{D_4(s;\Lambda)}.
\]
This holds first for distinct nodes, then by confluent limits. In particular $r=r_0$ and its sign is nonnegative. With centered nodes, $|D_4|\le e^{hR/2}$ and $|D_5(\Lambda,0)|\ge c_5 e^{-hR/2}$. Translation cancels for the constant residual. Consequently
\[
 r(t)\ge A\prod_{j=1}^4 |t-s_j|,\qquad
 A=\frac{\prod_{\Lambda}|\lambda|}{24}\,c_5 e^{-hR}.
\]

For a previous tile point $p'$ put $\lambda'=-2\pi i p'$. In the order-five interlacing integral use the very same random variables for exponent lists $(\Lambda,\lambda')$ and $(\Lambda,0)$. In **uncentered** coordinates the former has modulus at most $e^{|\Re\lambda'|/2}\mathbb E e^A$, now taking $A$ to be the uncentered real contribution of the first four terms. The latter has modulus at least $c_5\mathbb E e^A$ because the original four imaginary parts sum to zero. Hence
\[
 |r_{\lambda'}(t)|\le L(p')\,r(t),\quad
 L(p')=\frac{e^{\pi|\Im p'|}}{c_5}
 \prod_{s\in\{z_0,z_1\}}\frac{|p'-s|\,|p'+\overline s|}{|s|^2}.
\]
Coincident exponents give zero residual directly. Integrating, the quadrature error at $p'$ is bounded by $L(p')$ times the removed mass. Indeed the interpolant is integrated exactly and both residuals vanish on the support of $\eta$.

For any monic quartic $P$, the sublevel set $\{|P|\le u\}$ in a cell has length $s\le(128u)^{1/4}$. Choose five quantile points at the five affine Chebyshev extrema on length $s$ in the arclength coordinate of this closed set. Physical distances are at least the corresponding arclength distances. The order-four divided difference of $P$ is 1. The sum of the absolute Lagrange leading coefficients at Chebyshev extrema on length $s$ is $128/s^4$, since the alternating values of $T_4$ realize equality and its scaled leading coefficient is $8(2/s)^4$. Thus $1\le128u/s^4$. The zero-length case requires no estimate. With a density at most 2, the mass on the sublevel set is at most $2(128u)^{1/4}$. Integrating this distribution bound (or its inverse quantile) gives
\[
 \int_{\rm cell}|P|\,d\omega\ \ge\ \int_0^m\frac{(v/2)^4}{128}\,dv
 =\frac{m^5}{10240}.
\]
Take $P(t)=\prod_j(t-s_j)$. For zero-mass cells choose zero quadrature. Jensen's inequality for the $K$ cell masses gives a total mass saving of at least
\[
 A\frac{\beta^5}{10240K^4}\ \ge\
 A\frac{(1/4)^5}{10240K^4}.
\]
If this exceeds $\delta$ and $\delta L(p')<\epsilon$ for all earlier tile points, mix the summed positive quadrature with $\omega$ in the unique proportion that removes exactly $\delta$ mass. The two exact moments persist. Every older test has error at most its $L(p')$ times the *actual* mass removed, as required.

### Numerical inequalities and coverage

The checker authenticates the first compressed archive part by SHA-256 against the pinned v13 manifest and reads the header. All parts sharing that header and covering the primary contour is an imported conclusion of the published coverage check. The rational boxes in the transfer file cover the complete primary ellipse and every closed auxiliary ellipse twice, once as a current question and once as a prior question. Exact endpoint extrema on quadrant subdivisions or interval trigonometry check the coverings independently. [Pinned upstream SHA-256 list](https://github.com/tejasvi/autocorrelation-lower-bounds/blob/v13/signed/nested/PARTS_SHA256SUMS).

Some initial arcs cannot contain a crossing. Their rational normals $v$ have $\Re(vS)>0$, and both checkers verify $\sup_\omega\int\Re(vK_z)\,d\omega<\Re(vS(z))$ there. They integrate upper bounds using the bathtub fill of the largest spatial cell values, with density cap 2 and total mass $\beta$. The Arb check centers each angular subinterval, bounds the motion of $K$ and interpolates the lower bound for $S$ using its first two derivatives. The independent mpmath check evaluates $S$ on a rectangle, interpolates the spatial kernel from both endpoints, and controls angular variation by a first-derivative bound. These checks use $|\partial_z K|\le\pi e^{\pi Y}$, $|\partial_t K|\le2\pi |z| e^{\pi Y}$, the corresponding squared factors for second derivatives, and $|S''|\le(\pi^2/3)e^{\pi Y}$.

For all remaining primary/current box pairs the file supplies an integer $K$. For each pair the verifiers bound $R,B,Q$ above, $|z_0|,|z_1|$ below, and every product of earlier-frequency distance factors above. They check the positive determinant factors and the two strict inequalities in the last paragraph of the quadrature proof. The costliest distance calculation uses integer square roots and upward rounding in one implementation, and directed binary64 interval operations in the other. All trigonometric and exponential certification uses Arb or mpmath.iv. Search code and floating-point choices of $K$ are outside the trusted calculation.
