/- Derived from LineEnds.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760BandLine
noncomputable section
open Classical Private617
namespace FixGraph.Front.Inversion
open FixGraph.Front.Replacement
set_option maxHeartbeats 3700000
set_option maxRecDepth 24000
variable {x y p z m peak cap J L M C T : Rat}

theorem fracNN {x y : Rat} (px : 0 ≤ x) (py : 0 < y) : 0 ≤ x/y := by
  apply canR py
  rw [Rat.zero_mul,Rat.div_mul_cancel (by grind)]
  exact px

/-- A second endpoint at the largest useful value of the second list.
    The clipping is essential when the pairwise bound dominates all the way. -/
theorem clippedEnds (x0 : 0 ≤ x) (xp : x ≤ p) (ord : x ≤ y)
    (prod : x*y ≤ p*p) (l : 0 ≤ L) (one : C-x ≤ J) (two : T-x-y ≤ J)
    (yc : y ≤ cap) (pc : p < cap)
    (left : let d := max p (min cap (T-C))
            let w := p*p/d
            w+m/2-L*(T-d-w) ≤ M)
    (right : p+m/2-L*(T-2*p) ≤ M) :
    x+m/2-L*J ≤ M := by
  by_cases low : T-C ≤ p
  · have h := Rat.mul_le_mul_of_nonneg_left (show T-2*p ≤ J by grind) l
    grind
  let D := min cap (T-C)
  have g : p ≤ D := leMinCaps (by grind) (by grind)
  have dg : 0 < D := by
    unfold D
    change 0 < if cap ≤ T-C then cap else T-C
    split <;> grind
  have rewriteD : max p (min cap (T-C)) = D := if_pos g
  dsimp only at left
  rw [rewriteD] at left
  have first : T-D-x ≤ J := by
    unfold D
    change T-(if cap ≤ T-C then cap else T-C)-x ≤ J
    split <;> grind
  refine twoEnds (C:=T-D) (Δ:=D) (t:=p*p/D) x0 (by grind) ord prod l first
    (by grind) (Rat.le_of_lt dg) (fracNN (Rat.mul_nonneg (by grind) (by grind)) dg)
    (Rat.div_mul_cancel (by grind)) left (by grind)

theorem freeEnds (x0 : 0 ≤ x) (z0 : 0 ≤ z) (ord : x ≤ y)
    (prod : x*y ≤ z*z) (l : 0 ≤ L) (one : C-x ≤ J) (two : T-x-y ≤ J)
    (left : let w := z*z/max z (T-C)
            w+m/4-L*(C-w) ≤ M)
    (right : z+m/4-L*max (C-z) (T-2*z) ≤ M) :
    x+m/4-L*J ≤ M := by
  by_cases low : T-C ≤ z
  · have h : max (C-z) (T-2*z)=C-z := by
      change (if C-z ≤ T-2*z then T-2*z else C-z) = _
      split <;> grind
    rw [h] at right
    exact oneEnd x0 z0 ord prod l one right
  have dg : 0 < T-C := by grind
  have h : max z (T-C)=T-C := if_pos (show z ≤ T-C by grind)
  have g : max (C-z) (T-2*z)=T-2*z := if_pos (show C-z ≤ T-2*z by grind)
  dsimp only at left
  rw [h] at left
  rw [g] at right
  refine twoEnds (C:=C) (Δ:=T-C) (t:=z*z/(T-C)) x0 z0 ord prod l one
    (by grind) (Rat.le_of_lt dg) (fracNN (Rat.mul_nonneg z0 z0) dg)
    (Rat.div_mul_cancel (by grind)) left (by grind)
end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.clippedEnds
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.freeEnds
