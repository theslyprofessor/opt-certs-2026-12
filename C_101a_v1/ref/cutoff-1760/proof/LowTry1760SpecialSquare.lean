/- Derived from SpecialSquare.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760CapBasics
import LowTry1760MixPrice
import LowNewArithmetic
noncomputable section
open Classical Private617
namespace FixGraph.Front.Inversion
open FixGraph.Front.Replacement (canR qSquare maxBoth)
set_option maxHeartbeats 4800000

variable {a b c d u v x y z s r η l h k land : Rat}

/-- Two distinguished, separately weighted signed parts. No sign
condition on the two deficits, the signed input or the two shifts. -/
theorem completeShifts (pv : 0 < v) (ident : v+sq a+sq b=1)
    (x y z : Rat) :
    sq (x+a*y+b*z) - sq y - sq z ≤ sq x/v := by
  suffices ∀ S : Rat, S=x+a*y+b*z → sq S-sq y-sq z ≤ sq x/v from this _ rfl
  intro S he
  apply canR pv
  rw [Rat.div_mul_cancel (by grind)]
  have n := qSquare (x-v*S)
  have o := Rat.mul_nonneg (Rat.le_of_lt pv) (qSquare (y-a*S))
  have p := Rat.mul_nonneg (Rat.le_of_lt pv) (qSquare (z-b*S))
  unfold sq at *
  have f := congrArg (fun w => v*S*S*w) ident
  have g := congrArg (fun w => v*S*w) he
  grind

private theorem raiseSq (pv : 0 < v) (px : 0 ≤ x) (h : x ≤ y) :
    sq x/v ≤ sq y/v := by
  apply canR pv
  rw [Rat.div_mul_cancel (by grind),Rat.div_mul_cancel (by grind)]
  have := Rat.mul_nonneg (show 0 ≤ y-x by grind) (show 0 ≤ y+x by grind)
  unfold sq
  grind

/-- Increasing a weighted special deficit also increases its subtracted
diagonal, which must be retained in the comparison. -/
theorem raiseDiag (pv : 0 < v) (uv : v ≤ 1) (pc : 0 ≤ c)
    (ps : 0 ≤ s) (up : s ≤ h) :
    sq (c+s)/v-sq s ≤ sq (c+h)/v-sq h := by
  apply canR pv
  have e₁ : sq (c+s)/v*v=sq (c+s) := Rat.div_mul_cancel (by grind)
  have e₂ : sq (c+h)/v*v=sq (c+h) := Rat.div_mul_cancel (by grind)
  have y := Rat.mul_nonneg (show 0 ≤ h-s by grind) pc
  have z := Rat.mul_nonneg (show 0 ≤ 1-v by grind)
    (Rat.mul_nonneg (show 0 ≤ h-s by grind) (show 0 ≤ h+s by grind))
  unfold sq at *
  grind

theorem specialQuad (pv : 0 < v) (uv : v ≤ 1) (pu : 0 ≤ u)
    (pd : -η ≤ d) (ud : d ≤ x) (pe : 0 ≤ η)
    (pl : 0 ≤ l) (ul : l ≤ land)
    (ps : 0 ≤ s) (us : s ≤ h) (pr : 0 ≤ r) (ur : r ≤ k) :
    sq (u*d-l-s-r)/v-sq s-sq r ≤
      max (sq (u*x)/v) (sq (u*η+land+h+k)/v-sq h-sq k) := by
  obtain ⟨left,right⟩ := maxBoth (sq (u*x)/v) (sq (u*η+land+h+k)/v-sq h-sq k)
  by_cases pos : 0 ≤ u*d-l-s-r
  · have a := Rat.mul_le_mul_of_nonneg_left ud pu
    have g := raiseSq pv pos (show u*d-l-s-r ≤ u*x by grind)
    have j : 0 ≤ sq s := qSquare s
    have m : 0 ≤ sq r := qSquare r
    exact Rat.le_trans (by grind) left
  · have a := Rat.mul_le_mul_of_nonneg_left pd pu
    have lo := Rat.mul_nonneg pu pe
    have g := raiseSq pv (show 0 ≤ -(u*d-l-s-r) by grind)
      (show -(u*d-l-s-r) ≤ u*η+land+s+r by grind)
    rw [show sq (-(u*d-l-s-r))=sq (u*d-l-s-r) by unfold sq; grind] at g
    have j := raiseDiag pv uv (show 0 ≤ u*η+land+s by grind) pr ur
    have m := raiseDiag pv uv (show 0 ≤ u*η+land+k by grind) ps us
    rw [show u*η+land+k+s=u*η+land+s+k by grind,
        show u*η+land+k+h=u*η+land+h+k by grind] at m
    exact Rat.le_trans (by grind) right

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.completeShifts
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.specialQuad
