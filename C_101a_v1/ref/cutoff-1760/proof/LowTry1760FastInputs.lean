/- Derived from FastInputs.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760SlotSingle
import LowTry1760SlotDecode
import LowTry1760SlotTransition

noncomputable section
open Classical Private617
namespace FixGraph.Front.Extension
open Replacement Inversion
set_option maxHeartbeats 10000000
set_option maxRecDepth 75000

/- The checker embeds the same two star estimates many times. Factor the
seven arguments out once, before any of the arithmetic endpoint decoders
unfold. Both extractions follow from the literal booleans of fixed. -/
abbrev Tape617 := Rat → Rat → Rat → Rat → Rat → Rat → Rat → Prop

def withPrices (r : Row) (R extra : Nat) (tail u : Rat) (read : Tape617) : Prop :=
  let n : Rat := (r.n+extra : Nat)
  let e := 1/(R : Rat)
  let P := 1/(1-r.w-r.p0)
  let K := n
  let firstA := min tail (1-u+r.x)
  let firstEta := min (firstA*(P-1)) ((1-u)*(1-1/P))
  let L := r.mult
  let J := err r L e u K
  let J2 := err r 2 e u K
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
  read e K U x eta A beta

def endChecks (r : Row) (u e K U x eta A beta : Rat) : Prop :=
  let n := K
  let P := 1/(1-r.w-r.p0)
  let g := sq r.a + e
  let lo := lower r e
  let xi := r.q/2+r.a*(P-1)+e
  let th := min (r.l-xi-e) (lo-r.Q/2-r.a*(P-1)-2*e)
  let H := 1-r.a-xi
  let f0 := 1-r.a-r.l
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
  decide (0 < th ∧ hi-1+eta < 1 ∧ r.s ≤ B/2 ∧ B/2 ≤ H-r.w ∧ H-r.w ≤ hi ∧
          D < r.s ∧ eta ≤ D ∧ eta ≤ D2 ∧ 0 < d ∧ d ≤ E ∧ 0 < f ∧
          f ≤ F) = true ∧
  pairOk f 0 = true ∧ pairOk F (remnant r e 2 r.p2 r.s) = true ∧
  hv r.s (B-r.s) (r.s-D+pay) = true ∧
  hv r.s (B-r.s+eta/(2*r.s-e)) (r.s-D) = true ∧
  checkY (B/2) = true ∧ checkY (min hi cross) = true ∧ checkY hi = true ∧
  checkA r.s = true ∧ checkA (r.V+r.a*P) = true

private theorem saveTen {a g l r b c d h i j k : Bool}
    (ok : (a && g && l && r && b && c && d && h && i && j && k)=true) :
    g=true ∧ l=true ∧ r=true ∧ b=true ∧ c=true ∧ d=true ∧ h=true ∧ i=true ∧
      j=true ∧ k=true := by
  simp only [Bool.and_eq_true] at ok
  exact ⟨ok.1.1.1.1.1.1.1.1.1.2,ok.1.1.1.1.1.1.1.1.2,ok.1.1.1.1.1.1.1.2,
    ok.1.1.1.1.1.1.2,ok.1.1.1.1.1.2,ok.1.1.1.1.2,ok.1.1.1.2,ok.1.1.2,ok.1.2,ok.2⟩

theorem withPrices.sound {v : Row} {i R : Nat} {B u : Rat} (ok : fixed v R i B u = true) :
    withPrices v R i B u (endChecks v u) := by
  dsimp only [withPrices,endChecks]
  exact saveTen ok

theorem withPrices.named {v : Row} {i : Nat} {B u : Rat} {f : Tape617}
    (g : withPrices v 1760 i B u f) :
    let K : Rat := (v.n+i : Nat)
    f (1/1760) K (Replacement.budget v B u K) (lastX v B u K) (margin v B u K)
      (room v B u K) (touchBeta v B u K) := by
  intro K
  dsimp only [withPrices] at g
  simp only [Rat.natCast_ofNat] at g
  exact g

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.withPrices.sound
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.withPrices.named
