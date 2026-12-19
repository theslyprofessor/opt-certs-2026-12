/- Derived from LineProduct.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760BandLine
import LowTry1760MixPrice
noncomputable section
open Classical Private617
namespace FixGraph.Front.Inversion
open FixGraph.Front.Replacement (canR qSquare)
set_option maxHeartbeats 4100000
set_option maxRecDepth 60000

variable {q k x y g e B C b D n p z z4 : Rat}

def payCross (q x y g e B C : Rat) :=
  2*q*(q-1)*(q-1)*(x*y) ≤ (q-1)*(g*g) + q*q*(q-1)*e + q*(B+q*C)

def crosses (q x y g e b D n : Rat) :=
  payCross q x y g e (2*b) 0 ∧ payCross q x y g e (2*g*D+D*D+e*n*n) (2*e*n)

/-- Division-free monotonicity of all terms of T1 on support bands. -/
theorem payCross.shrink (h : payCross q x y g e B C)
    (hk : 2 ≤ k) (l : k ≤ q) (pe : 0 ≤ e) (pb : 0 ≤ B) (pc : 0 ≤ C) :
    payCross k x y g e B C := by
  have k0 : 0 ≤ k := by grind
  have q0 : 0 < q := by grind
  have u : 0 ≤ k-1 := by grind
  have t : 0 < q-1 := by grind
  have t0 := Rat.le_of_lt t
  have w : 0 ≤ q-k := by grind
  have qk := Rat.mul_nonneg (Rat.le_of_lt q0) k0
  have big : 0 ≤ q*k-1 := by
    have := Rat.mul_le_mul_of_nonneg_left hk (Rat.le_of_lt q0)
    grind
  have h1 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg
    (Rat.mul_nonneg t0 u) w) (show 0 ≤ q+k-1 by grind)) (qSquare g)
  have h2 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg
    (Rat.mul_nonneg qk t0) u) w) pe
  have h3 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg qk w)
    (show 0 ≤ q+k-2 by grind)) pb
  have h4 := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg qk w) big) pc
  unfold payCross at *
  have a := Rat.mul_le_mul_of_nonneg_left h (Rat.mul_nonneg k0 (qSquare (k-1)))
  apply canR (Rat.mul_pos q0 (Rat.mul_pos t t))
  grind

theorem crossScale {k : Rat} (h : crosses q x y g e b D n)
    (hk : 2 ≤ k) (l : k ≤ q) (pe : 0 ≤ e) (pb : 0 ≤ b) (pg : 0 ≤ g)
    (pd : 0 ≤ D) (pn : 0 ≤ n) :
    2*k*(k-1)*(k-1)*(x*y) ≤ (k-1)*sq g + k*k*(k-1)*e +
      2*k*lineInc b g D e n k := by
  have positive : 0 ≤ 2*g*D+D*D+e*n*n := by
    have := Rat.mul_nonneg pg pd
    have := qSquare D
    have := Rat.mul_nonneg pe (qSquare n)
    grind
  have a := h.1.shrink hk l pe (by grind) (by grind)
  have c := h.2.shrink hk l pe positive (by have := Rat.mul_nonneg pe pn; grind)
  unfold payCross at a c
  let f := g*D+sq D/2+e*(k*n+sq n/2)
  change _ ≤ (k-1)*sq g+k*k*(k-1)*e+2*k*(if b ≤ f then b else f)
  split <;> unfold f sq at * <;> grind

theorem crossBi (h : crosses q x y g e b D n)
    (t : Radius b g D e n p z z4) (hq : 2 ≤ q) :
    x*y ≤ sq p := by
  have a := crossScale h (k:=2) (by grind) hq t.ne t.nb t.ng t.nd t.nn
  have := t.hp
  grind

theorem crossTri (h : crosses q x y g e b D n)
    (t : Radius b g D e n p z z4) (hq : 3 ≤ q) :
    x*y ≤ sq z := by
  have a := crossScale h (k:=3) (by grind) hq t.ne t.nb t.ng t.nd t.nn
  have := t.hz
  grind

theorem crossQuad (h : crosses q x y g e b D n)
    (t : Radius b g D e n p z z4) (hq : 4 ≤ q) :
    x*y ≤ sq z4 := by
  have a := crossScale h (k:=4) (by grind) hq t.ne t.nb t.ng t.nd t.nn
  have := t.hz4
  grind

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.crossScale
