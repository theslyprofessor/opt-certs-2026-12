/- Derived from ExpenseRule.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760ExpenseCases
noncomputable section
open Classical Private617
namespace FixGraph.Front.Inversion
open FixGraph.Front.Replacement (canR)
set_option maxHeartbeats 5400000

variable {m g x y J a q p z z4 n b D e cap L M : Rat}

private theorem allowanceAt (h : 2 ≤ q) (pm : 0 < m) (am : a*(2*(q-1))=m) :
    a ≤ m/2 := by
  have t : m/2*2=m := Rat.div_mul_cancel (by grind)
  have pos : 0 ≤ m/2 := by grind
  have := Rat.mul_le_mul_of_nonneg_left h pos
  apply canR (show 0 < 2*(q-1) by grind)
  grind

theorem selectLine (pm : 0 < m) (hq : q=2 ∨ q=3 ∨ 4 ≤ q)
    (px : 0 ≤ x) (ord : x ≤ y) (am : a*(2*(q-1))=m) (uy : (q-1)*y ≤ cap)
    (prod : crosses q x y g e b D n) (rad : Radius b g D e n p z z4)
    (f : chargeFloor q 1 m g x J) (s : chargeFloor q 2 m g (x+y) J)
    (rule : lineRule m g cap p z z4 L M) : x+a-L*J ≤ M := by
  have h : 2 ≤ q := by grind
  have p2 := crossBi prod rad h
  apply rule x y a J px ord (firstLimit px rad.np ord p2) (allowanceAt h pm am)
  rcases hq with hh | hh | hh
  · subst q
    have t : m/2*2=m := Rat.div_mul_cancel (by grind)
    exact Or.inl ⟨by grind,p2,by grind,twoExpense pm f s⟩
  · subst q
    have t : m/4*4=m := Rat.div_mul_cancel (by grind)
    exact Or.inr (Or.inl ⟨by grind,crossTri prod rad (by grind),threeExpense pm f s⟩)
  · have t : m/6*6=m := Rat.div_mul_cancel (by grind)
    have pos : 0 ≤ m/6 := by grind
    have au : a ≤ m/6 := by
      have := Rat.mul_le_mul_of_nonneg_left hh pos
      apply canR (show 0 < 2*(q-1) by grind)
      grind
    have p4 := firstLimit px rad.nz4 ord (crossQuad prod rad hh)
    have lift := fourExpense pm hh f
    exact Or.inr (Or.inr ⟨au,p4,by grind⟩)

theorem simpleLimit (h : 2 ≤ q) (px : 0 ≤ x) (ord : x ≤ y)
    (prod : crosses q x y g e b D n)
    (pp : 0 ≤ p) (pb : 0 ≤ b) (pe : 0 ≤ e)
    (rad : e + sq g/4 + b ≤ sq p) : x ≤ p := by
  have t := prod.1.shrink (k:=2) (by grind) h pe (by grind) (by grind)
  unfold payCross at t
  apply firstLimit px pp ord
  have a : sq g/4*4=sq g := Rat.div_mul_cancel (by grind)
  unfold sq at *
  grind

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.selectLine
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.simpleLimit
