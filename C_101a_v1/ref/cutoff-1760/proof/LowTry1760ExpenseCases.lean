/- Derived from ExpenseCases.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760RawExpense
import LowTry1760LineProduct

noncomputable section
open Classical Private617
namespace FixGraph.Front.Inversion
open FixGraph.Front.Replacement (canR qSquare)
set_option maxHeartbeats 4900000
set_option maxRecDepth 60000

variable {m g x y J a q p z z4 n b D e cap : Rat}

private theorem m2 (u v : Rat) (eqn : u=2*v) : max 0 u = 2*max 0 v := by
  change (if 0≤u then u else 0) = 2*(if 0≤v then v else 0)
  split <;> split <;> grind

private theorem m4 (u v : Rat) (eqn : u=4*v) : max 0 u = 4*max 0 v := by
  change (if 0≤u then u else 0) = 4*(if 0≤v then v else 0)
  split <;> split <;> grind

theorem twoExpense (pm : 0 < m)
    (f : chargeFloor 2 1 m g x J) (s : chargeFloor 2 2 m g (x+y) J) :
    let g2 := min g (2*m)
    1-5*m/4+sq (max 0 (3*m/2-g))/(2*m)-x ≤ J ∧
    2-2*g2+sq g2/(2*m)-x-y ≤ J := by
  intro g2
  simp only [chargeFloor] at f s
  have p : 0 < 2*m := by grind
  have n2 : 3*m/2*2=3*m := Rat.div_mul_cancel (by grind)
  have n4 : 5*m/4*4=5*m := Rat.div_mul_cancel (by grind)
  have e := congrArg (fun t => t*m) n4
  have g2max : max 0 (m*(2+2)-2*(2-1)*g) = 2*(2*m-g2) := by
    change (if 0 ≤ m*(2+2)-2*(2-1)*g then m*(2+2)-2*(2-1)*g else 0) =
      2*(2*m-(if g ≤ 2*m then g else 2*m))
    split <;> split <;> grind
  rw [m2 (m*(2+1)-2*(2-1)*g) (3*m/2-g) (by grind)] at f
  rw [g2max] at s
  constructor
  · apply canR p
    have a : sq (max 0 (3*m/2-g))/(2*m)*(2*m)=sq (max 0 (3*m/2-g)) :=
      Rat.div_mul_cancel (by grind)
    unfold sq at *
    grind
  · apply canR p
    have a : sq g2/(2*m)*(2*m)=sq g2 := Rat.div_mul_cancel (by grind)
    unfold sq at *
    grind

theorem threeExpense (pm : 0 < m)
    (f : chargeFloor 3 1 m g x J) (s : chargeFloor 3 2 m g (x+y) J) :
    1-3*m/8+sq (max 0 (m-g))/(3*m)-x ≤ J ∧
    3/2-9*m/16+sq (max 0 (5*m/4-g))/(3*m)-x-y ≤ J := by
  simp only [chargeFloor] at f s
  have p : 0 < 3*m := by grind
  have n8 : 3*m/8*8=3*m := Rat.div_mul_cancel (by grind)
  have n4 : 5*m/4*4=5*m := Rat.div_mul_cancel (by grind)
  have n16 : 9*m/16*16=9*m := Rat.div_mul_cancel (by grind)
  have e := congrArg (fun t => t*m) n8
  have u := congrArg (fun t => t*m) n16
  rw [m4 (m*(3+1)-2*(3-1)*g) (m-g) (by grind)] at f
  rw [m4 (m*(3+2)-2*(3-1)*g) (5*m/4-g) (by grind)] at s
  constructor
  · apply canR p
    have a : sq (max 0 (m-g))/(3*m)*(3*m)=sq (max 0 (m-g)) :=
      Rat.div_mul_cancel (by grind)
    unfold sq at *
    grind
  · apply canR p
    have a : sq (max 0 (5*m/4-g))/(3*m)*(3*m)=sq (max 0 (5*m/4-g)) :=
      Rat.div_mul_cancel (by grind)
    unfold sq at *
    grind

theorem fourExpense (pm : 0 < m) (hq : 4 ≤ q) (f : chargeFloor q 1 m g x J) :
    1-x-7*m/36 ≤ J := by
  simp only [chargeFloor] at f
  have n := qSquare (max 0 (m*(q+1)-2*(q-1)*g))
  have n36 : 7*m/36*36=7*m := Rat.div_mul_cancel (by grind)
  have ev := congrArg (fun t => q*(q-1)*(q-1)*m*t) n36
  have r := Rat.mul_nonneg
    (Rat.mul_nonneg (show 0 ≤ q-4 by grind) (show 0 ≤ 7*q+5 by grind))
    (Rat.mul_nonneg (show 0 ≤ q by grind) (qSquare m))
  have b : 0 < q-1 := by grind
  apply canR (Rat.mul_pos (show 0 < q by grind) (Rat.mul_pos (Rat.mul_pos b b) pm))
  grind

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.twoExpense
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.threeExpense
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.fourExpense
