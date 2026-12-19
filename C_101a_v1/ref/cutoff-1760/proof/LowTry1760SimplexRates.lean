/- Derived from SimplexRates.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760SimplexLists
noncomputable section
open Classical Private617
namespace FixGraph.Front.Inversion
open FixGraph.Front.Replacement
set_option maxHeartbeats 4600000

variable {D E u v b c y z : Rat}

private theorem chord (ord : D ≤ E) (p : 0 ≤ u) (h : u ≤ 1) :
    E*D ≤ (D+(E-D)*u)*(E-(E-D)*u) := by
  have q : 0 ≤ E-D := by grind
  have a := Rat.mul_nonneg (Rat.mul_nonneg q p)
    (Rat.mul_nonneg q (show 0 ≤ 1-u by grind))
  grind

private theorem shorten (pd : 0 < D) (ord : D ≤ E) (h : u ≤ 1) :
    0 < E-(E-D)*u := by
  have a := Rat.mul_nonneg (show 0 ≤ E-D by grind) (show 0 ≤ 1-u by grind)
  grind

private theorem passRate (pe : 0 < b)
    (eq : z*b=c) (py : 0 < y) (u : b ≤ c*y) : 1/y ≤ z := by
  have h := congrArg (fun w => w*y) eq
  have k := canR (x:=1) (y:=z*y) pe (by grind)
  apply canR py
  rw [Rat.div_mul_cancel (by grind)]
  exact k

theorem oneShort (pd : 0 < D) (ord : D ≤ E) (p : 0 ≤ u) (h : u ≤ 1)
    (s : E-(E-D)*u ≤ y) (price : z*(E*D)=D+(E-D)*u) :
    1/y ≤ z := by
  have q := shorten pd ord h
  have lo : 0 < D+(E-D)*u := by
    have := Rat.mul_nonneg (show 0 ≤ E-D by grind) p
    grind
  apply passRate (Rat.mul_pos (show 0 < E by grind) pd) price (by grind)
  exact Rat.le_trans (chord ord p h) (Rat.mul_le_mul_of_nonneg_left s (Rat.le_of_lt lo))

theorem twoShort (pd : 0 < D) (ord : D ≤ E)
    (p : 0 ≤ u) (q : 0 ≤ v) (h : u+v ≤ 1)
    (s : E-(E-D)*u ≤ y) (t : E-(E-D)*v ≤ b)
    (price : z*(E*E*D)=D+(E-D)*(u+v)) :
    1/(y*b) ≤ z := by
  have pe : 0 < E := by grind
  have a := shorten (u:=u) pd ord (by grind)
  have l := shorten (u:=v) pd ord (by grind)
  have eu := Rat.mul_nonneg (show 0 ≤ E-D by grind) p
  have ev := Rat.mul_nonneg (show 0 ≤ E-D by grind) q
  have lo : E*(E-(E-D)*(u+v)) ≤ y*b := by
    have a₁ := Rat.mul_nonneg eu ev
    have a₂ := Rat.mul_le_mul_of_nonneg_right s (Rat.le_of_lt l)
    have a₃ := Rat.mul_le_mul_of_nonneg_left t (show 0 ≤ y by grind)
    grind
  apply passRate (Rat.mul_pos (Rat.mul_pos pe pe) pd) price
    (Rat.mul_pos (by grind) (by grind))
  have b₁ := Rat.mul_le_mul_of_nonneg_left
    (chord ord (show 0 ≤ u+v by grind) h) (Rat.le_of_lt pe)
  have b₂ := Rat.mul_le_mul_of_nonneg_left lo (show 0 ≤ D+(E-D)*(u+v) by grind)
  grind

def lowRate {V : Type} (D E : Rat) (i t : V) := if t=i then 1/D else 1/E

variable {V : Type} [Space V]
variable {H : V → Prop} {m π : V → Rat} {i j : V}

theorem LossMixture.one (g : LossMixture H D E m π) (hi : H i) :
    1/m i ≤ rows H (fun t => π t*lowRate D E i t) := by
  have pd := g.positive
  have pe : 0 < E := by have := g.ord; grind
  have h : π i ≤ 1 := by have b := atomLoad hi g.nn; rw [g.prob] at b; exact b
  apply oneShort pd g.ord (g.nn i hi) h (g.covers i hi)
  have ee : 1/E*E=1 := Rat.div_mul_cancel (by grind)
  have dd : 1/D*D=1 := Rat.div_mul_cancel (by grind)
  have pt (t : V) (_ : H t) :
      π t * lowRate D E i t * (E*D) = D*π t+(E-D)*(atom i t*π t) := by
    by_cases eq : t=i
    · rw [lowRate,if_pos eq,atom,pos eq,Rat.intCast_ofNat]
      have := congrArg (fun w => w*E*π t) dd
      grind
    · rw [lowRate,if_neg eq,atom,neg eq,Rat.intCast_ofNat]
      have := congrArg (fun w => w*D*π t) ee
      grind
  rw [←qRight,qEq pt,qAdd,qMul,qMul,atomRows hi,g.prob,Rat.mul_one]

/-- For distinct origins the same corner probabilities bound the
product, even though the identity of the cheapest list changes. -/
theorem LossMixture.two (g : LossMixture H D E m π) (hi : H i) (hj : H j) (ne : i ≠ j) :
    1/(m i*m j) ≤ rows H (fun t => π t*(lowRate D E i t*lowRate D E j t)) := by
  have pd := g.positive
  have pe : 0 < E := by have := g.ord; grind
  apply twoShort pd g.ord (g.nn i hi) (g.nn j hj) (g.sumLE hi hj ne)
    (g.covers i hi) (g.covers j hj)
  have ee : 1/E*E=1 := Rat.div_mul_cancel (by grind)
  have dd : 1/D*D=1 := Rat.div_mul_cancel (by grind)
  have pt (t : V) (_ : H t) :
      π t * (lowRate D E i t*lowRate D E j t) * (E*E*D) =
      D*π t+(E-D)*(atom i t*π t+atom j t*π t) := by
    have eq₁ := congrArg (fun w => w*π t*E*(1/D*D)) ee
    have eq₂ := congrArg (fun w => w*π t*E) dd
    by_cases hx : t=i
    · have hy : t ≠ j := by grind
      rw [lowRate,lowRate,if_pos hx,if_neg hy,atom,atom,pos hx,neg hy,
        Rat.intCast_ofNat,Rat.intCast_ofNat]
      grind
    by_cases hy : t=j
    · rw [lowRate,lowRate,if_neg hx,if_pos hy,atom,atom,neg hx,pos hy,
        Rat.intCast_ofNat,Rat.intCast_ofNat]
      grind
    rw [lowRate,lowRate,if_neg hx,if_neg hy,atom,atom,neg hx,neg hy,
      Rat.intCast_ofNat]
    have e₁ := congrArg (fun w => w*π t*D*(1/E*E)) ee
    have e₂ := congrArg (fun w => w*π t*D) ee
    grind
  rw [←qRight,qEq pt,qAdd,qMul,qMul,qAdd,atomRows hi,atomRows hj,g.prob,Rat.mul_one]

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.LossMixture.one
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.LossMixture.two
