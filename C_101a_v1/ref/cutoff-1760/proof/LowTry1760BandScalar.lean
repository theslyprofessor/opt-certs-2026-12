/- Derived from BandScalar.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760CapBasics
noncomputable section
open Classical Private617
namespace FixGraph.Front.Replacement
set_option maxHeartbeats 4200000

def bandLag (J F L z : Rat) := min (J-2*z) (F-2*(L-1)*z)
def bandMax (a b J F L w : Rat) :=
  let knot := min b (max a ((F-J)/(2*(L-2))))
  let c := fun z => z+w*bandLag J F L z
  max (c a) (max (c knot) (c b))

private theorem lineBound {a z b C D limit : Rat} (lo : a ≤ z) (hi : z ≤ b)
    (l : C+D*a ≤ limit) (h : C+D*b ≤ limit) :
    C+D*z ≤ limit := by
  by_cases p : 0 ≤ D
  · have := Rat.mul_le_mul_of_nonneg_left hi p
    grind
  · have := Rat.mul_le_mul_of_nonneg_left lo (show 0 ≤ -D by grind)
    grind

private theorem lagBefore {J F L z : Rat} (p : 2 < L) (h : z ≤ (F-J)/(2*(L-2))) :
    bandLag J F L z = J-2*z := by
  have u : 0 < 2*(L-2) := by grind
  have b := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt u)
  rw [Rat.div_mul_cancel (by grind)] at b
  change (if J-2*z ≤ F-2*(L-1)*z then J-2*z else F-2*(L-1)*z) = J-2*z
  rw [if_pos (by grind)]

private theorem lagAfter {J F L z : Rat} (p : 2 < L) (h : (F-J)/(2*(L-2)) ≤ z) :
    bandLag J F L z = F-2*(L-1)*z := by
  have b := (divRight (x:=F-J) (c:=z) (show 0 < 2*(L-2) by grind)).mp h
  change (if J-2*z ≤ F-2*(L-1)*z then J-2*z else F-2*(L-1)*z) = F-2*(L-1)*z
  split <;> grind

variable {a b z J F L w δ μ spread fee rate mass : Rat}

theorem bandCost (p : 2 < L) (lo : a ≤ z) (hi : z ≤ b) :
    z+w*bandLag J F L z ≤ bandMax a b J F L w := by
  let x := (F-J)/(2*(L-2))
  let y := min b (max a x)
  let c := fun t => t+w*bandLag J F L t
  let m := bandMax a b J F L w
  have u : c a ≤ m := (maxBoth (c a) (max (c y) (c b))).1
  have v : c y ≤ m := Rat.le_trans (maxBoth (c y) (c b)).1
    (maxBoth (c a) (max (c y) (c b))).2
  have t : c b ≤ m := Rat.le_trans (maxBoth (c y) (c b)).2
    (maxBoth (c a) (max (c y) (c b))).2
  unfold c at u v t
  by_cases q : z ≤ x
  · have ax := Rat.le_trans lo q
    have mx : max a x=x := by change (if a≤x then x else a)=x; rw [if_pos ax]
    have yx : y ≤ x := by unfold y; rw [mx]; exact (minCaps _ _).2
    have zy : z ≤ y := by unfold y; rw [mx]; exact leMinCaps hi q
    rw [lagBefore p ax] at u
    rw [lagBefore p yx] at v
    rw [lagBefore p q]
    have f := lineBound (C:=w*J) (D:=1-2*w) (limit:=m) lo zy (by grind) (by grind)
    change z+w*(J-2*z) ≤ m
    grind
  · have xz : x ≤ z := by grind
    have xb := Rat.le_trans xz hi
    have mx : max a x ≤ z := by
      change (if a≤x then x else a) ≤ z
      split <;> assumption
    have xy : x ≤ y := leMinCaps xb (maxBoth a x).2
    have yz : y ≤ z := Rat.le_trans (minCaps b (max a x)).2 mx
    rw [lagAfter p xy] at v
    rw [lagAfter p xb] at t
    rw [lagAfter p xz]
    have f := lineBound (C:=w*F) (D:=1-2*w*(L-1)) (limit:=m) yz hi
      (by grind) (by grind)
    change z+w*(F-2*(L-1)*z) ≤ m
    grind

def rateAdjust (w spread fee v rate mass : Rat) :=
  if rate>w then min v ((spread*rate*mass+(rate-w)*fee)/(rate-w+spread)) else v

theorem rateCost {v : Rat} (h : μ ≤ v) (ps : 0 ≤ spread)
    (l : μ ≤ z+w*δ) (u : μ ≤ fee+spread*δ) (r : z ≤ rate*(mass-δ)) :
    μ ≤ rateAdjust w spread fee v rate mass := by
  unfold rateAdjust
  split
  · apply leMinCaps h
    apply canR (show 0 < rate-w+spread by grind)
    rw [Rat.div_mul_cancel (by grind)]
    have a := Rat.mul_le_mul_of_nonneg_left l ps
    have b := Rat.mul_le_mul_of_nonneg_left u (show 0 ≤ rate-w by grind)
    have c := Rat.mul_le_mul_of_nonneg_left r ps
    grind
  · exact h

theorem lagCap (p : 2 < L) (lo : a ≤ z) (j : δ+2*z ≤ J) (f : δ+2*(L-1)*z ≤ F) :
    δ ≤ bandLag J F L a := by
  have t := Rat.mul_le_mul_of_nonneg_left lo (show 0 ≤ 2*(L-1) by grind)
  exact leMinCaps (by grind) (by grind)

theorem bandSimple (p : 2 < L) (lo : a ≤ z) (hi : z ≤ b)
    (j : δ+2*z ≤ J) (f : δ+2*(L-1)*z ≤ F)
    (pw : 0 ≤ w) (pay : μ ≤ z+w*δ) :
    μ ≤ bandMax a b J F L w := by
  have h := Rat.mul_le_mul_of_nonneg_left (lagCap p Rat.le_refl j f) pw
  exact Rat.le_trans (by grind) (bandCost p lo hi)

theorem bandClones (p : 2 < L) (lo : a ≤ z) (hi : z ≤ b)
    (j : δ+2*z ≤ J) (f : δ+2*(L-1)*z ≤ F)
    (pw : 0 ≤ w) (ps : 0 ≤ spread)
    (pay : μ ≤ z+w*δ) (bill : μ ≤ fee+spread*δ) :
    let v := rateAdjust w spread fee
      (min (bandMax a b J F L w) (fee+spread*bandLag J F L a)) (1/2) J
    μ ≤ rateAdjust w spread fee v (1/(2*(L-1))) F := by
  have first := bandSimple p lo hi j f pw pay
  have late := Rat.mul_le_mul_of_nonneg_left (lagCap p lo j f) ps
  have r1 : z ≤ (1/2)*(J-δ) := by
    apply canR (show (0:Rat)<2 by grind)
    rw [Rat.mul_comm _ (J-δ),Rat.mul_assoc,Rat.div_mul_cancel (by grind)]
    grind
  have r2 : z ≤ (1/(2*(L-1)))*(F-δ) := by
    apply canR (show 0 < 2*(L-1) by grind)
    rw [Rat.mul_comm _ (F-δ),Rat.mul_assoc,Rat.div_mul_cancel (by grind)]
    grind
  exact rateCost (rateCost (leMinCaps first (by grind)) ps pay bill r1) ps pay bill r2

end FixGraph.Front.Replacement
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.bandSimple
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.bandClones
