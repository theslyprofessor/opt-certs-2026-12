/- Derived from FlowActual.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760FlowLayers
noncomputable section
open Classical Private617
namespace FixGraph.Front.Inversion
open FixGraph.Front.Replacement
set_option maxHeartbeats 5800000
set_option maxRecDepth 60000

variable {J V : Type} [Space J] [Space V]
variable {G : Graph V} {P : V → Prop} {B : V → V → Prop}
variable {S T : J → Prop} {m σ : J → Rat} {f : J → V → Rat}
variable {d y : Rat} {i j : J}

def rawFlow (σ : J → Rat) (f : J → V → Rat) := fun i x => σ i*f i x

def listFloor (S : J → Prop) (m : J → Rat) (y : Rat) (i : J) :=
  if S i then y else m i

def jointAt (S : J → Prop) (m : J → Rat) (d y : Rat) (i j : J) :=
  ordinaryAt S d m i j+(1/y)*specialAt S d m i j+(d/sq y)*pairAt S i j

omit [Space J] in
theorem rawCost (G : Graph V) (P : V → Prop) (B : V → V → Prop)
    (f : J → V → Rat) (σ : J → Rat) (i j : J) :
    flowCost G P B (rawFlow σ f) i j = σ i*σ j*flowCost G P B f i j := by
  unfold flowCost channel rawFlow
  rw [←qMul]
  apply qEq
  intro l _
  rw [←qMul]
  apply qEq
  intro h _
  by_cases e : l=h
  · rw [if_pos e,if_pos e,Rat.mul_zero]
  rw [if_neg e,if_neg e,←qMul]
  apply qEq
  intro x _
  rw [←qMul]
  apply qEq
  intro z _
  grind

private theorem multInv {x y d : Rat} (px : 0 < x) (py : 0 < y) :
    (1/x)*(d*(1/y))*(x*y)=d := by
  have a := congrArg (fun w => w*d*(1/y)*y) (show 1/x*x=1 from Rat.div_mul_cancel (by grind))
  have b := congrArg (fun w => w*d) (show 1/y*y=1 from Rat.div_mul_cancel (by grind))
  grind

omit [Space J] in
theorem jointExact (ne : i ≠ j) (pi : 0 < listFloor S m y i)
    (pj : 0 < listFloor S m y j) (d : Rat) :
    jointAt S m d y i j*(listFloor S m y i*listFloor S m y j)=d := by
  by_cases x : S i
  · by_cases z : S j
    · have py : 0 < y := by simpa [listFloor,x] using pi
      have q : 0 < sq y := Rat.mul_pos py py
      have p : (d/sq y)*sq y=d := Rat.div_mul_cancel (by grind)
      simpa [jointAt,listFloor,ordinaryAt,specialAt,pairAt,ne,x,z,
        Rat.add_zero,sq,Rat.zero_add] using p
    · have py : 0 < y := by simpa [listFloor,x] using pi
      have pm : 0 < m j := by simpa [listFloor,z] using pj
      simpa [jointAt,listFloor,ordinaryAt,specialAt,pairAt,ne,x,z,
        Rat.add_zero,Rat.zero_add] using
        multInv (d:=d) py pm
  · by_cases z : S j
    · have py : 0 < y := by simpa [listFloor,z] using pj
      have pm : 0 < m i := by simpa [listFloor,x] using pi
      have h := multInv (d:=d) py pm
      rw [Rat.mul_comm y] at h
      simpa [jointAt,listFloor,ordinaryAt,specialAt,pairAt,ne,x,z,
        Rat.add_zero,Rat.zero_add] using h
    · have pm : 0 < m i := by simpa [listFloor,x] using pi
      have pn : 0 < m j := by simpa [listFloor,z] using pj
      have q := Rat.mul_pos pm pn
      have h := congrArg (fun w => d*w)
        (show 1/(m i*m j)*(m i*m j)=1 from Rat.div_mul_cancel (by grind))
      have k : (d*(1/(m i*m j)))*(m i*m j)=d := by grind
      simpa [jointAt,listFloor,ordinaryAt,specialAt,pairAt,ne,x,z,
        Rat.add_zero,Rat.zero_add] using k

omit [Space J] in
theorem inflate (ne : i ≠ j) (pd : 0 ≤ d)
    (pi : 0 < listFloor S m y i) (pj : 0 < listFloor S m y j)
    (si : listFloor S m y i ≤ σ i) (sj : listFloor S m y j ≤ σ j) :
    d ≤ jointAt S m d y i j*(σ i*σ j) := by
  have eq := jointExact ne pi pj d
  have nn : 0 ≤ jointAt S m d y i j := by
    apply canR (Rat.mul_pos pi pj)
    rw [Rat.zero_mul,eq]
    exact pd
  have p := Rat.mul_le_mul_of_nonneg_right si (Rat.le_of_lt pj)
  have q := Rat.mul_le_mul_of_nonneg_left sj (Rat.le_trans (Rat.le_of_lt pi) si)
  have t := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans p q) nn
  rw [eq] at t
  exact t

omit [Space J] in
theorem rawPoint
    (nn : 0 ≤ flowCost G P B f i j) (pd : 0 ≤ d)
    (pi : 0 < listFloor S m y i) (pj : 0 < listFloor S m y j)
    (si : listFloor S m y i ≤ σ i) (sj : listFloor S m y j ≤ σ j) :
    d*(if i=j then 0 else flowCost G P B f i j) ≤
      jointAt S m d y i j*flowCost G P B (rawFlow σ f) i j := by
  by_cases ne : i=j
  · subst j
    have z : jointAt S m d y i i=0 := by simp [jointAt,ordinaryAt,specialAt,pairAt,Rat.add_zero]
    rw [if_pos rfl,z,Rat.zero_mul,Rat.mul_zero]
    exact Rat.le_refl
  · have h := Rat.mul_le_mul_of_nonneg_right (inflate ne pd pi pj si sj) nn
    rw [if_neg ne,rawCost]
    grind

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.rawCost
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.jointExact
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.rawPoint
