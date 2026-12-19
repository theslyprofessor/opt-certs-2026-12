/- Derived from FlexRates.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760SimplexCost
import LowTry1760MixPrice
noncomputable section
open Classical Private617
namespace FixGraph.Front.Inversion
open FixGraph.Front.Replacement
set_option maxHeartbeats 4700000

variable {V : Type} [Space V] {D E y z u v X Y : Rat}
variable {H : V → Prop} {m π f : V → Rat} {i j : V}

/-- The supporting line at the actual product of two list masses.
Its input at a corner can be any positive number. -/
theorem reciprocalLine {a b : Rat} (pb : 0 < b) : 2*a-b ≤ (1/b)*(a*a) := by
  have t := qSquare (a-b)
  have ee : (1/b)*b=1 := Rat.div_mul_cancel (by grind)
  have h := congrArg (fun w => w*a*a) ee
  apply canR pb
  grind

theorem LossMixture.jensen (l : LossMixture H D E m π)
    (py : 0 < y) (lo : ∀ t, H t → 0 < f t)
    (avg : rows H (fun t => π t*f t) ≤ y) :
    Priced H π (1/y) (fun t => 1/f t) := by
  have le : rows H (fun t => π t*(2*y)-π t*f t) ≤
      rows H (fun t => (π t*(1/f t))*(y*y)) := by
    apply qMono
    intro t ht
    have b := Rat.mul_le_mul_of_nonneg_left (reciprocalLine (a:=y) (lo t ht)) (l.nn t ht)
    grind
  rw [qSub,qRight H π,l.prob,Rat.one_mul,qRight] at le
  unfold Priced
  apply canR (Rat.mul_pos py py)
  have a := congrArg (fun w => w*y) (show 1/y*y=1 from Rat.div_mul_cancel (by grind))
  grind

def cornerMass {V : Type} (X a : Rat) (i t : V) := X-a*atom i t

theorem LossMixture.linear (l : LossMixture H D E m π)
    (hi : H i) (X u : Rat) :
    rows H (fun t => π t*cornerMass X u i t) = X-u*π i := by
  have h : rows H (fun t => π t*cornerMass X u i t) =
      rows H (fun t => π t*X-u*(atom i t*π t)) := by
    apply qEq
    intro t _
    unfold cornerMass
    grind
  rw [h,qSub,qRight,l.prob,qMul,atomRows hi,Rat.one_mul]

/-- Different origins have nonpositive covariance of low-list indicators.
Hence their corner products average at most the product of the two
means. The two service losses can be unequal. -/
theorem LossMixture.negative (l : LossMixture H D E m π) (hi : H i)
    (hj : H j) (ne : i ≠ j) (pu : 0 ≤ u) (pv : 0 ≤ v) (X Y : Rat) :
    rows H (fun t => π t*(cornerMass X u i t*cornerMass Y v j t)) ≤
      (X-u*π i)*(Y-v*π j) := by
  have h : rows H (fun t => π t*(cornerMass X u i t*cornerMass Y v j t)) =
      rows H (fun t => π t*(X*Y) - u*Y*(atom i t*π t) - v*X*(atom j t*π t)) := by
    apply qEq
    intro t _
    have off : atom i t=0 ∨ atom j t=0 := by
      by_cases eq : t=i
      · right; rw [atom,neg (show t≠j by grind), Rat.intCast_ofNat]
      · left; rw [atom,neg eq,Rat.intCast_ofNat]
    unfold cornerMass
    rcases off with e|e <;> rw [e] <;> grind
  rw [h,qSub,qSub,qRight,l.prob,qMul,qMul,atomRows hi,atomRows hj]
  have := Rat.mul_nonneg (Rat.mul_nonneg pu (l.nn i hi)) (Rat.mul_nonneg pv (l.nn j hj))
  grind

omit [Space V] in
private theorem massPos (p : 0 < X-u) (q : 0 ≤ u) (i t : V) : 0 < cornerMass X u i t := by
  by_cases eq : t=i
  · rw [cornerMass,atom,pos eq,Rat.intCast_ofNat,Rat.mul_one]
    exact p
  · rw [cornerMass,atom,neg eq,Rat.intCast_ofNat,Rat.mul_zero]
    grind

theorem LossMixture.flexOne (l : LossMixture H D E m π) (hi : H i)
    (pu : 0 ≤ u) (px : 0 < X-u) (h : X-u*π i ≤ y) :
    Priced H π (1/y) (fun t => 1/cornerMass X u i t) := by
  have p := atomLoad hi l.nn
  rw [l.prob] at p
  have k := Rat.mul_le_mul_of_nonneg_left p pu
  apply l.jensen (f:=cornerMass X u i) (by grind) (fun t _ => massPos px pu i t)
  rw [l.linear hi]
  exact h

theorem LossMixture.flexTwo (l : LossMixture H D E m π) (hi : H i)
    (hj : H j) (ne : i ≠ j)
    (pu : 0 ≤ u) (pv : 0 ≤ v) (px : 0 < X-u) (py : 0 < Y-v)
    (h : X-u*π i ≤ y) (k : Y-v*π j ≤ z) :
    Priced H π (1/(y*z)) (fun t => 1/(cornerMass X u i t*cornerMass Y v j t)) := by
  have p := atomLoad hi l.nn
  have q := atomLoad hj l.nn
  rw [l.prob] at p q
  have c := Rat.mul_le_mul_of_nonneg_left p pu
  have d := Rat.mul_le_mul_of_nonneg_left q pv
  apply l.jensen (f:=fun t => cornerMass X u i t*cornerMass Y v j t)
    (Rat.mul_pos (by grind) (by grind))
    (fun t _ => Rat.mul_pos (massPos px pu i t) (massPos py pv j t))
  have a := l.negative hi hj ne pu pv X Y
  have b := Rat.mul_le_mul_of_nonneg_right h (show 0 ≤ Y-v*π j by grind)
  have e := Rat.mul_le_mul_of_nonneg_left k (show 0 ≤ y by grind)
  grind

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.LossMixture.jensen
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.LossMixture.negative
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.LossMixture.flexTwo
