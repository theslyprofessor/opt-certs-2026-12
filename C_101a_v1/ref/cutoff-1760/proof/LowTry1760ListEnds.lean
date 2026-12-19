/- Derived from ListEnds.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760CapBasics

noncomputable section
namespace FixGraph.Front.Inversion
open FixGraph.Front.Replacement (canR)
set_option maxHeartbeats 3000000

variable {x y Z L J C Δ t a b : Rat}

theorem firstLimit (x0 : 0 ≤ x) (z0 : 0 ≤ Z) (ord : x ≤ y)
    (prod : x*y ≤ Z*Z) : x ≤ Z := by
  have s := Rat.mul_le_mul_of_nonneg_left ord x0
  apply Classical.byContradiction
  intro h
  have p := Rat.mul_pos (show 0 < x-Z by grind) (show 0 < x+Z by grind)
  grind

/-- One endpoint suffices whenever only the first expense is needed. -/
theorem oneEnd (x0 : 0 ≤ x) (z0 : 0 ≤ Z) (ord : x ≤ y)
    (prod : x*y ≤ Z*Z) (l : 0 ≤ L) (one : C-x ≤ J)
    (endpt : Z+a-L*(C-Z) ≤ b) : x+a-L*J ≤ b := by
  have hi := firstLimit x0 z0 ord prod
  have g := Rat.mul_le_mul_of_nonneg_left (show C-Z ≤ J by grind) l
  grind

/-- Polynomial chord certificate. The product constraint and the two
endpoints of the interval pay for Z·y below the descending chord. -/
private theorem listChord (pos : 0 < x) (hi : x ≤ Z)
    (prod : x*y ≤ Z*Z) (cross : Z*Z ≤ Δ*x) :
    Z*y ≤ Z*Δ + Z*Z - Δ*x := by
  have q := Rat.mul_nonneg (show 0 ≤ Z-x by grind) (show 0 ≤ Δ*x-Z*Z by grind)
  have z := Rat.mul_le_mul_of_nonneg_left prod (show 0 ≤ Z by grind)
  apply canR pos
  grind

/-- Kink at t·Δ=Z². This includes Z=0, where x is forced to zero.
There is no step that divides by x or by Δ at a vanishing endpoint. -/
theorem twoEnds (x0 : 0 ≤ x) (z0 : 0 ≤ Z) (ord : x ≤ y)
    (prod : x*y ≤ Z*Z) (l : 0 ≤ L) (one : C-x ≤ J) (two : C+Δ-x-y ≤ J)
    (d : 0 ≤ Δ) (pt : 0 ≤ t) (cross : t*Δ=Z*Z)
    (left : t+a-L*(C-t) ≤ b) (right : Z+a-L*(C+Δ-2*Z) ≤ b) :
    x+a-L*J ≤ b := by
  have hi := firstLimit x0 z0 ord prod
  by_cases small : x ≤ t
  · have q := Rat.mul_le_mul_of_nonneg_left (show C-t ≤ J by grind) l
    grind
  have pos : 0 < x := by grind
  have pz : 0 < Z := by grind
  have low := Rat.mul_le_mul_of_nonneg_left (show t ≤ x by grind) d
  have chord := listChord (Δ:=Δ) pos hi prod (by grind)
  have m := Rat.mul_le_mul_of_nonneg_left chord l
  have j := Rat.mul_le_mul_of_nonneg_left two (Rat.mul_nonneg l z0)
  apply canR pz
  by_cases up : 0 ≤ Z + L*(Z-Δ)
  · have q := Rat.mul_le_mul_of_nonneg_left hi up
    have e := Rat.mul_le_mul_of_nonneg_left right z0
    grind
  · have q := Rat.mul_nonneg (show 0 ≤ x-t by grind) (show 0 ≤ -(Z+L*(Z-Δ)) by grind)
    have e := Rat.mul_le_mul_of_nonneg_left left z0
    have c := congrArg (fun u => L*u) cross
    grind

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.oneEnd
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.twoEnds
