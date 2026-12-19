/- Derived from Arithmetic.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Adapted imports and estimates for the three-row argument in the 1,760 proof. -/
import Init

/- Exact finite arithmetic for the 1,760 bound in 101a.
   The combinatorial argument and its reduction to these inequalities are in ../Argument.md. -/
namespace Private617

/-- Additional base-10 root witnesses. Each is checked by rational
    squaring before its value can be used. -/
structure Roots where
  low : Nat
  high : Nat
  hi0 : Nat
  hi1 : Nat
  hi2 : Nat
  hi3 : Nat
  hi4 : Nat
  hi5 : Nat
  hi6 : Nat
  hi7 : Nat
  hi8 : Nat
  hi9 : Nat
  hi10 : Nat
  hi11 : Nat
  hi12 : Nat
  hi13 : Nat
  hi14 : Nat
  hi15 : Nat
  tri0 : Nat
  tri1 : Nat
  tri2 : Nat
  tri3 : Nat
  tri4 : Nat
  tri5 : Nat
  tri6 : Nat
  tri7 : Nat
  tri8 : Nat
  tri9 : Nat
  tri10 : Nat
  tri11 : Nat
  tri12 : Nat
  tri13 : Nat
  tri14 : Nat
  tri15 : Nat
  quad0 : Nat
  quad1 : Nat
  quad2 : Nat
  quad3 : Nat
  quad4 : Nat
  quad5 : Nat
  quad6 : Nat
  quad7 : Nat
  quad8 : Nat
  quad9 : Nat
  quad10 : Nat
  quad11 : Nat
  quad12 : Nat
  quad13 : Nat
  quad14 : Nat
  quad15 : Nat

structure Row where
  n : Nat
  keep : Nat
  a : Rat
  m : Rat
  w : Rat
  s : Rat
  V : Rat
  l : Rat
  q : Rat
  x : Rat
  p0 : Rat
  p : Rat
  p1 : Rat
  p2 : Rat
  Q : Rat
  mult : Rat
  roots : Roots
  nextRoots : Roots

def row (n keep a m w s V l q x p0 p p1 p2 Q mult : Nat) (roots nextRoots : Roots) : Row :=
  let u := fun z : Nat => (z : Rat) / 1000000000
  let t := fun z : Nat => (z : Rat) / 1000000000000
  ⟨n,keep,u a,u m,u w,u s,u V,u l,u q,u x,t p0,t p,t p1,t p2,u Q,u mult,roots,nextRoots⟩

def sq (u : Rat) := u * u
def globalOK (R : Nat) : Bool := decide (1500 ≤ R)
structure Load where
  c : Rat
  cap : Rat
  off : Rat
  base : Rat
  perA : Rat

def sparse (a e z p : Rat) : Bool := decide (a < 2*(p-e)*(1-z-p))

def discount (r : Row) (e : Rat) : Rat :=
  let P := 1/(1-r.w-r.p0)
  min (1-e-r.V-r.a*P-r.Q) (r.w/(P-1))

def saved (r : Row) (e : Rat) : Rat :=
  let P := 1/(1-r.w-r.p0)
  discount r e * max 0 (r.a*(P-1)-e)

def lower (r : Row) (e : Rat) : Rat :=
  let off := r.a*(1/(1-r.w-r.p0)-1)
  let limit := (r.Q*(r.Q/2+e)+sq r.a/2-saved r e)/(r.Q-2*r.a)
  if discount r e < 0 then r.l else
    min r.l (max r.w (max (r.Q/2+off+2*e) limit) + 11/1000000)

def load (r : Row) (e j p : Rat) : Load :=
  let v := j*r.l
  let lo := lower r e
  let vs := j*lo
  let tau := 1-j*r.a/r.Q*(if j = 1 then (r.V-2*lo)/(r.V-lo) else 1)
  let b := 1-(r.m+e)/2
  let price := if 0 < v then (vs+p)/(1-vs-p) + 1 - 1/(1-r.w-r.p0) else 0
  let far := fun z => (max 0 (1-price*(b-z)))/(z-v)
  let direct := r.m * far r.V
  let endpt := b-r.a/r.m
  let high := if r.V < endpt then
    max (r.a*far r.V/(b-r.V)) (r.m*far endpt) else direct
  let slope := (r.p-p)/(r.V-vs)
  let per := fun z h => (z+h)/(z*(1-z-h))
  let coeff := (1+slope)/(1-vs-p)
  let short := coeff / (tau*(1-r.V-r.p))
  let knot := min r.V (vs+(r.l-lo)*r.Q/r.a)
  let tiny := if j = 0 then r.a * max (per r.w r.p0) (per r.V r.p)
              else if j = 2 ∧ knot < r.V then
                r.a*coeff*max (1/(tau*(1-knot-r.p))) ((r.V-vs)/((r.V-v)*(1-r.V-r.p)))
              else r.a * short
  let unit := if v = 0 then 1 + max (r.p0/r.w) (r.p/r.V)
              else (1+slope)/(tau*(1-r.w-r.p0)*(1-vs-p))
  let base := 1/(b-v)
  let X := 1-r.V-r.p
  let branch := b-r.V < X ∧ r.V < endpt
  let large := if branch then max (r.m*far endpt) (r.a*max 0 (1/X-price)/(r.V-v)) else high
  let other := if branch then max (far endpt/(1+r.a/r.m))
        (max 0 (1-price*X)/(1+X)/(r.V-v)) else far r.V/(1+b-r.V)
  ⟨max unit (max base other),max tiny (max large (r.m/(b-v))),
   (if v = 0 then 0 else (vs+p)/(1-vs-p)),base,
   max (if j = 0 then tiny/r.a else short) ((far r.V-base)/(b-r.V))⟩

def rowOK (r : Row) (R : Nat) (prev : Nat) (tail : Rat) : Bool :=
  let e := 1/(R : Rat)
  let P := 1/(1-r.w-r.p0)
  let L := r.mult
  let lo := lower r e
  let xi := r.q/2+r.a*(P-1)+e
  decide (2 ≤ L ∧ 2*r.a < r.Q ∧ r.Q ≤ r.q ∧ r.V+r.a*P+e < 1 ∧
    r.w < lo ∧ lo ≤ r.l ∧ (lo = r.l ∨ 2*r.a*lo+sq r.a/2 < r.Q*(lo-e-r.Q/2)+saved r e) ∧
    r.Q/2+r.a*(P-1)+2*e < lo ∧ 3 ≤ r.n ∧ r.n < R ∧ prev ≤ r.n ∧ (r.keep = r.n ∨ r.keep = r.n+1) ∧
    0 < tail ∧ tail ≤ 1 ∧ 0 < r.a ∧ 0 < r.m ∧ r.m ≤ 1 ∧ 0 < r.w ∧ r.w < r.l ∧
    2*r.l < r.V ∧ r.V < 1-(r.m+e)/2 ∧ 0 < r.q ∧ r.q+2*e < 1 ∧
    0 < r.x ∧ r.x ≤ 3/10 ∧ e < 2*r.s ∧ 2*r.s < 1 ∧
    e ≤ r.p0 ∧ r.p0 ≤ r.p1 ∧ r.p1 ≤ r.p2 ∧ r.p2 ≤ r.p ∧ r.p+r.V < 1 ∧
    sq r.a + e < sq r.w ∧ r.a < r.q*(r.l+r.a-e-r.q/2) ∧
    xi+e < r.l ∧ r.l-xi < r.s ∧ r.w+r.a*P < r.s ∧
    r.s < r.V+r.a*P ∧ r.V+r.a*P < 1 ∧ r.w ≤ 1-r.a-r.l ∧
    r.s < 1-r.a-xi-r.w ∧ L*(load r e 0 r.p0).cap < 1 ∧
    (load r e 1 r.p1).cap < 1 ∧ (load r e 2 r.p2).cap < 1) &&
  sparse r.a e r.w r.p0 && sparse r.a e r.V r.p &&
  sparse r.a e lo r.p1 && sparse r.a e (2*lo) r.p2

def atEnd (L e a n c d u : Rat) : Rat :=
  let z := L*c*(1+d-u)
  max (sq d) (sq (d-a*z)) + e*(sq (n+z)-n)
def err (r : Row) (L e u k d : Rat) : Rat :=
  atEnd L e r.a k (load r e 0 r.p0).c d u

/-- Upper load when the actual contact threshold in the given light row is b. -/
def capAt (r : Row) (e j p b : Rat) : Rat :=
  let lo := lower r e
  let vs := j*lo
  let tau := 1-j*r.a/r.Q*(if j = 1 then (r.V-2*lo)/(r.V-lo) else 1)
  let slope := (r.p-p)/(r.V-vs)
  let knot := min r.V (2*lo+(b-lo)*r.Q/r.a)
  let sh := r.a*(1+slope)/(1-vs-p)*max (1/(tau*(1-knot-r.p))) ((r.V-vs)/((r.V-j*b)*(1-r.V-r.p)))
  let B := 1-(r.m+e)/2
  let price := (vs+p)/(1-vs-p)+1-1/(1-r.w-r.p0)
  let far := fun z => max 0 (1-price*(B-z))/(z-j*b)
  let v := B-r.a/r.m
  let lg := if B-r.a/r.m ≤ r.V then r.m*far r.V else max (r.a*far r.V/(B-r.V)) (r.m*far v)
  let X := 1-r.V-r.p
  let large := if B-r.V < X ∧ r.V < v then
      max (r.m*far v) (r.a*max 0 (1/X-price)/(r.V-j*b)) else lg
  max sh (max (r.m/(B-j*b)) large)

/-- The two charge budgets include one rounding error per active row. -/
def remnant (r : Row) (e j p z : Rat) : Rat :=
  let lo := lower r e
  let delta := r.a*(1/(1-r.w-r.p0)-1)
  let xi := r.q/2+delta+e
  let th := min (r.l-xi-e) (lo-r.Q/2-delta-2*e)
  let hi := min r.l (lo+r.a*(r.V-2*lo)/r.Q)
  let a := (load r e j p).cap
  let basic := a*max 0 (z-r.l+xi)*(1-r.q/(2*(z+r.a+delta)))
  let alt := fun b => capAt r e j p b*max 0 (z-b+r.Q/2+delta+e)
  let alt2 := if lo < r.l then max (alt lo) (alt hi)*(1-r.Q/(2*(z+delta))) else 0
  max 0 (max basic alt2) + a*e*z/(th+e)

def capOk (r : Row) (e j p : Rat) : Bool :=
  let lo := lower r e
  let hi := min r.l (lo+r.a*(r.V-2*lo)/r.Q)
  decide (0 < capAt r e j p lo ∧ capAt r e j p lo ≤ capAt r e j p hi ∧
          capAt r e j p hi ≤ (load r e j p).cap)

def heavy (r : Row) (e eta K U x A C W Q B D hi : Rat) (z E pay : Rat) : Bool :=
  let delta := r.a*(1/(1-r.w-r.p0)-1)
  let nu := min r.q (r.l+r.a-e)
  let tau := r.l-nu/2-delta-e
  let slope := 1-nu/(2*(hi+r.a+delta))
  let f0 := 1-r.a-r.l
  let cross := tau+(f0-r.w)/slope
  let f := max r.w (f0-slope*max 0 (z-tau))
  let rem := remnant r e 1 r.p1
  let charge := rem z
  let partialCharge := rem (max 0 (z-cross))
  let M := (load r e 1 r.p1).cap
  let land := min (r.a*Q) (M*A)
  let chosen := fun (y ex : Rat) (present : Bool) =>
    let direct := if present then (C-W)/E+W/min y E else C/E
    decide (direct+ex < pay) ||
    (decide (z = r.s) && ([8,9,10,11,12,13,14,15,16,17,18,19] : List Rat).any (fun i =>
     let t := i/20
     let w := t*E
     let j := if present then min 1 (w/y) else 0
     let fixup := if present then W*max 0 (1/y-1/w) else 0
     let bound := fun (u v : Rat) =>
       let quad := max (sq (u*x)/v) (sq (u*eta+land+j*r.a)/v-sq (j*r.a))
       let cb := sq (1+t+u*(K-2)+j+Q)-1-sq t-sq u*(K-2)-sq j
       decide (0 < v ∧ (U+(quad+e*cb)/2)/w+fixup+ex < pay)
     let h := 1-z-e
     let rh := E/h
     decide (t*(E-z+pay) ≥ pay) &&
       (bound t (t*(2-t)) || (decide (E ≤ h ∧ w*(h-D) ≥ pay*h) &&
           bound (t*rh) (1-sq (1-t*rh)-sq (1-rh))))))
  let sparseOk := chosen f0 charge false
  let filled := fun y a => chosen y a true
  decide (0 < slope ∧ slope < 1 ∧ 0 < nu ∧ 0 < tau ∧ B/2 ≤ cross ∧
      0 < f ∧ f ≤ f0 ∧ 0 < D ∧ 0 < pay ∧ z ≤ E) &&
    sparseOk && filled f0 charge && filled f partialCharge

def rootVal (x : Nat) : Rat := (x : Rat) / 1000000000000

/-- Candidate dual weights for the minimum-degree pivot. The zero pair is included. -/
def better (w k pa m cap peak z z4 : Rat) : Rat :=
  if 0 < m ∧ pa < cap then
    let g2 := min peak (2*m)
    let t2 := 2-2*g2+sq g2/(2*m)
    let C1 := 1-5*m/4+sq (max 0 (3*m/2-peak))/(2*m)
    let limit := max pa (min cap (t2-C1))
    let c2 := sq pa/limit
    let c := 1-3*m/8+sq (max 0 (m-peak))/(3*m)
    let h3 := 3/2-9*m/16+sq (max 0 (5*m/4-peak))/(3*m)
    let y := sq z/max z (h3-c)
    let h := pa+m/2
    let j := t2-2*pa
    let rest : List (Rat × Rat) := [
      (c2+m/2,t2-limit-c2),
      (y+m/4,c-y),
      (z+m/4,max (c-z) (h3-2*z)),
      (z4+m/6,1-z4-7*m/36),
      (0,0)]
    rest.foldl (fun best v =>
      if h > v.1 ∧ j > v.2 then
        let u := (h-v.1)/(j-v.2)
        let high := rest.foldl (fun z y => max z (y.1-u*y.2)) (h-u*j)
        min best (u+k*high)
      else best) w
  else w

/-- One of sixteen equal subintervals of added edge mass. -/
def starBand (cl : Bool) (x K count width e eta k J F L bound : Rat)
    (idx : Rat) (root triple quad : Nat) : Bool × Rat :=
  let a := bound*idx/16
  let b := bound*(idx+1)/16
  let d := fun z => min (J-2*z) (F-2*(L-1)*z)
  let H := rootVal root
  let peak := k*d a+eta+b/(1-e)
  let cap := 1+b/(1-e)
  let n := count/L
  let D := width/L
  let inc := fun (q : Rat) => min b (peak*D+sq D/2+e*(q*n+sq n/2))
  let p := if cl then e+sq peak/4+inc 2 else e*cap+sq peak/4+b
  let w0 := k*(H+k*d a/2)
  let w := if cl then better w0 k H (k*d a) cap peak (rootVal triple) (rootVal quad) else w0
  let knot := min b (max a ((F-J)/(2*(L-2))))
  let cost := fun z => z+w*d z
  let bybin := max (cost a) (max (cost knot) (cost b))
  if cl then
    let t := min 1 (count/K)
    let fee := (max (sq (t*x)) (sq (t*eta+width))+e*(sq (t*K+count)-sq t*K))/(2*t*(L-1))
    let spread := L*w/(L-1)
    let adjust := fun (v rate mass : Rat) =>
      if rate > w then min v ((spread*rate*mass+(rate-w)*fee)/(rate-w+spread)) else v
    let v := adjust (min bybin (fee+spread*d a)) (1/2) J
    (decide (p ≤ sq H ∧ sq peak/12+3*e/4+inc 3/4 ≤ sq (rootVal triple) ∧
        sq peak/24+2*e/3+inc 4/9 ≤ sq (rootVal quad) ∧ 0 < t ∧ t ≤ 1),adjust v (1/(2*(L-1))) F)
  else (decide (p ≤ sq H),bybin)

/-- The square-root branch is conditional. The original J/2 is
    retained when the stability lemma is out of range. -/
def star (cl : Bool) (x K count width : Rat) (e eta J beta L : Rat) (w : Roots) : Bool × Rat :=
  if J < 3/10 ∧ 2 < L then
    let F := (L-1)*beta
    let low := rootVal w.low
    let high := rootVal w.high
    let k := 2/(1+low)
    let p := e*(1+beta/(2*(1-e)))+sq (k*J+eta)/4+beta/2
    let cost := k*(high+k*J/2)
    let first := if cost < 1/2 then
        min (J/2) (max (beta/2) (cost*J+(1-2*cost)*max 0 (F-J)/(2*(L-2))))
      else J/2
    let band := starBand cl x K count width e eta k J F L (min J beta/2)
    let w0 := band 0 w.hi0 w.tri0 w.quad0
    let w1 := band 1 w.hi1 w.tri1 w.quad1
    let w2 := band 2 w.hi2 w.tri2 w.quad2
    let w3 := band 3 w.hi3 w.tri3 w.quad3
    let w4 := band 4 w.hi4 w.tri4 w.quad4
    let w5 := band 5 w.hi5 w.tri5 w.quad5
    let w6 := band 6 w.hi6 w.tri6 w.quad6
    let w7 := band 7 w.hi7 w.tri7 w.quad7
    let w8 := band 8 w.hi8 w.tri8 w.quad8
    let w9 := band 9 w.hi9 w.tri9 w.quad9
    let w10 := band 10 w.hi10 w.tri10 w.quad10
    let w11 := band 11 w.hi11 w.tri11 w.quad11
    let w12 := band 12 w.hi12 w.tri12 w.quad12
    let w13 := band 13 w.hi13 w.tri13 w.quad13
    let w14 := band 14 w.hi14 w.tri14 w.quad14
    let w15 := band 15 w.hi15 w.tri15 w.quad15
    (decide (sq low ≤ 1-J ∧ p ≤ sq high) && w0.1 && w1.1 && w2.1 && w3.1 && w4.1 && w5.1 && w6.1 && w7.1 && w8.1 && w9.1 && w10.1 && w11.1 && w12.1 && w13.1 && w14.1 && w15.1,
     min first (max (max (max (max w0.2 w1.2) (max w2.2 w3.2)) (max (max w4.2 w5.2) (max w6.2 w7.2))) (max (max (max w8.2 w9.2) (max w10.2 w11.2)) (max (max w12.2 w13.2) (max w14.2 w15.2)))))
  else (true,J/2)

def affPoint (M e u k width c b d : Rat) :=
  max (sq d) (sq (-d+width)) + e*(sq (k+M*(c*(1+d-u)+b))-k)

def affCost (M e u k width c b x eta : Rat) :=
  max (affPoint M e u k width c b x) (affPoint M e u k width c b (-eta))

def fixed (r : Row) (R extra : Nat) (tail u : Rat) : Bool :=
  let n : Rat := (r.n+extra : Nat)
  let e := 1/(R : Rat)
  let P := 1/(1-r.w-r.p0)
  let K := n
  let firstA := min tail (1-u+r.x)
  let firstEta := min (firstA*(P-1)) ((1-u)*(1-1/P))
  let g := sq r.a + e
  let L := r.mult
  let lo := lower r e
  let xi := r.q/2+r.a*(P-1)+e
  let th := min (r.l-xi-e) (lo-r.Q/2-r.a*(P-1)-2*e)
  let H := 1-r.a-xi
  let f0 := 1-r.a-r.l
  let J := err r L e u K
  let J2 := err r 2 e u K
  let gap := fun d => decide ((1+K/2)*J d < (L-1)*((K+2-e*3*K)*d-sq d-e*K*(K-1)))
  let initial := max (J2 r.x) (max (J2 (-firstEta)) (J2 0))
  let firstBeta := max (J r.x) (max (J (-firstEta)) (J 0)) / (L-1)
  let pivot := star false 0 0 0 0 e firstEta initial firstBeta L r.roots
  let x1 := min r.x (pivot.2/(1-e))
  let A := min tail (1-u+x1)
  let eta := min (A*(P-1)) ((1-u)*(1-1/P))
  let zero := load r e 0 r.p0
  let Q0 := min (zero.c*(1+x1-u))
    (zero.base*(1+x1-u)+max 0 (zero.perA-zero.base)*A)
  let refineJ := fun (t : Rat) (f : Rat → Rat) =>
    let land := t * min (r.a*Q0) (zero.cap*A)
    let tight := max (sq x1) (sq (eta+land)) + e*(sq (K+t*Q0)-K)
    min (min tight (max (f x1) (max (f (-eta)) (f 0))))
      (min (affCost t e u K land zero.c 0 x1 eta)
           (affCost t e u K land zero.base (max 0 (zero.perA-zero.base)*A) x1 eta))
  let beta := refineJ L J / (L-1)
  let feedback := star true x1 K (L*Q0) (L*min (r.a*Q0) (zero.cap*A)) e eta (refineJ 2 J2) beta L r.nextRoots
  let U := min pivot.2 feedback.2
  let x := min x1 (U/(1-e))
  let Z := (U+eta)/(2*r.s-e)+e
  let B := 1-Z
  let hi := 1+U/(1-e)
  let one := load r e 1 r.p1
  let two := load r e 2 r.p2
  let Q := fun t : Load => min (t.c*(1+x-u))
    (t.base*(1+x-u)+max 0 (t.perA-t.base)*A)
  let atD := fun (t : Load) (j d : Rat) =>
    let total := j + t.c*(1+d-u)
    max (sq x) (sq (max 0 (-d) + r.a*total) - j*sq r.a) +
      e * (sq (n+total) - (n+j))
  let cost := fun (t : Load) (j : Rat) =>
    let land := j*r.a + min (r.a*Q t) (t.cap*A)
    let tight := max (sq x) (sq (eta+land)-j*sq r.a)+e*(sq (K+j+Q t)-K-j)
    U + min tight (max (atD t j (-eta)) (atD t j x))/2
  let W := min ((beta+max (sq x) (sq eta+2*eta*r.a)+e*K*(K+1))/2) (U+e*(K+x)+r.a*eta)+g*Q one
  let C := max W (cost one 1)
  let D := min (A*one.off) ((1-u+x)*(lo+r.p1))
  let D2 := min (A*two.off) ((1-u)*(2*lo+r.p2))
  let pay := eta
  let delta := r.a*(P-1)
  let nu := min r.q (r.l+r.a-e)
  let tau := r.l-nu/2-delta-e
  let slope := 1-nu/(2*(hi+r.a+delta))
  let cross := tau+(f0-r.w)/slope
  let hv := heavy r e eta K U x A C W (Q one) B D hi
  let checkY := fun z => hv z (max z (B-z)) (z-D)
  let checkA := fun z =>
    let E := B-z
    let f := z-r.a*P
    let full := B-r.s
    let shortE := min full (1-z-e-(U+eta)/(2*z-e))
    let shortD := min (shortE+eta) (1-z-e-U/(2*z-e))-D
    let mid := (shortD+full)/2
    let assigned := decide ((C-W)/full+W/min f full < shortD) ||
      (decide ((C-W)/mid+W/min f mid < mid) &&
        ([8,9,10,11,12,13,14,15,16,17,18,19] : List Rat).any (fun i =>
          let t := i/20
          let w := t*full
          let j := min 1 (w/f)
          let v := t*(2-t)
          let land := min (r.a*Q one) (one.cap*A)
          let quad := max (sq (t*x)/v) (sq (t*eta+land+j*r.a)/v-sq (j*r.a))
          let cb := sq (1+t*(K-1)+j+Q one)-1-sq t*(K-1)-sq j
          decide (w ≥ shortD ∧ (U+(quad+e*cb)/2)/w+W*max 0 (1/f-1/w) < shortD)))
    decide (D < E ∧ 0 < f ∧ 0 < shortD ∧ shortD ≤ full ∧
      (C-W)/full+W/min f full+remnant r e 1 r.p1 z < full-D+pay) && assigned
  let E := 1-2*r.s
  let F := 1-r.a-2*r.l
  let f := F-max 0 (1-nu/(2*(r.s+r.a+delta)))*max 0 (r.s-tau)
  let d := E-2*Z+eta-D2+pay
  let C2 := cost two 2
  let w2 := (beta+max (sq x) (sq eta+4*eta*r.a+2*sq r.a)+e*(K+1)*(K+2))/2
  let W2 := min C2 (min w2 (2*(U+e*(K+x)+r.a*eta)+g)+2*g*Q two)
  let pairOk := fun width extra =>
    decide ((C2-W2)/E + W2/min width E + d*g/sq width + extra < d) ||
    ([6,7,8,9,10,11,12,13,14,15,16,17,18,19] : List Rat).any (fun i =>
      let t := i/20
      let w := t*(E-e)
      let j := min 1 (w/width)
      let v := t*(2-t)
      let land := min (r.a*Q two) (two.cap*A)
      let quad := max (sq (t*x)/v) (sq (t*eta+land+2*j*r.a)/v-2*sq (j*r.a))
      let cb := sq (1+t*(K-1)+2*j+Q two)-1-sq t*(K-1)-2*sq j
      decide (w ≥ d ∧ (U+(quad+e*cb)/2)/w+W2*max 0 (1/width-1/w)+
        g*max 0 (d/sq width-sq j/w)+extra < d))
  capOk r e 1 r.p1 && capOk r e 2 r.p2 && pivot.1 && feedback.1 && gap r.x && gap 1 &&
  decide (0 < th ∧ hi-1+eta < 1 ∧ r.s ≤ B/2 ∧ B/2 ≤ H-r.w ∧ H-r.w ≤ hi ∧
          D < r.s ∧ eta ≤ D ∧ eta ≤ D2 ∧ 0 < d ∧ d ≤ E ∧ 0 < f ∧
          f ≤ F) && pairOk f 0 && pairOk F (remnant r e 2 r.p2 r.s) &&
  hv r.s (B-r.s) (r.s-D+pay) &&
  (hv r.s (B-r.s+eta/(2*r.s-e)) (r.s-D)) &&
  checkY (B/2) && checkY (min hi cross) && checkY hi && checkA r.s && checkA (r.V+r.a*P)

/-- The first row fixes the common rank, retained count and light threshold.
The cumulative penalty u starts at zero. Each more heavily penalized set
uses the next row, and after the last row u must strictly exceed one. -/
def scheduleOK (R prev : Nat) (tail : Rat) (base : Row) : Nat → Rat → List Row → Bool
  | _, u, [] => decide (1 < u)
  | i, u, r::rs =>
    decide (r.n = base.n ∧ r.keep = base.keep ∧ r.a = base.a ∧ 0 ≤ u ∧ u ≤ 1 ∧ r.n+i < R) &&
    rowOK r R prev tail && fixed r R i tail u &&
    scheduleOK R prev tail base (i+1) (u+r.m) rs

def nextTail (origin : Rat) (prev : Nat) (tail : Rat) (r : Row) : Rat :=
  min (origin - r.a*((r.keep-3 : Nat) : Rat)) <| min (1-r.a*(r.keep : Rat)) (tail-r.a*((r.keep-prev : Nat) : Rat))

def valid (origin : Rat) (R : Nat) (prev : Nat) (tail : Rat) : List (List Row) → Prop
  | [] => tail ≤ 0
  | []::_ => False
  | (r::rs)::rest =>
    scheduleOK R prev tail r 0 0 (r::rs) = true ∧ valid origin R r.keep (nextTail origin prev tail r) rest

end Private617
