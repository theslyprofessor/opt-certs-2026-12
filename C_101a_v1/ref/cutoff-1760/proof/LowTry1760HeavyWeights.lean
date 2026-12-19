/- Derived from HeavyWeights.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760WeightedRows
noncomputable section
open Classical Private617
namespace FixGraph.Front.Replacement
open FixGraph.Front.Inversion
set_option maxHeartbeats 5000000
set_option maxRecDepth 60000

variable {V : Type} [Space V] {G : Graph V}
variable {P L H W O A D : V → Prop} {B : V → V → Prop}
variable {r : Int} {R t u q : Rat} {x y : V}

def exceptPair (H : V → Prop) (x y : V) := fun i => (H i ∧ i≠x) ∧ i≠y

theorem exceptSum (hx : H x) (hy : H y) (ne : x≠y) (f : V → Rat) :
    rows H f = rows (exceptPair H x y) f + f y + f x := by
  have h : H y ∧ y≠x := ⟨hy,Ne.symm ne⟩
  unfold exceptPair
  rw [weightedDrop hx,weightedDrop (T:=fun i => H i ∧ i≠x) (i:=y) h]

theorem weightDiag (hx : H x) (hy : H y) (ne : x≠y) (f : V → Rat) :
    sq (f x) + sq (f y) ≤ rows H (fun i => sq (f i)) := by
  have n : 0 ≤ rows (exceptPair H x y) (fun i => sq (f i)) := qNonneg fun i _ => rowSqNN (f i)
  rw [exceptSum hx hy ne]
  grind

theorem weightTiers (hx : H x) (hy : H y) (ne : x≠y) (w : V → Rat)
    (wx : w x=1) (wy : w y=t) (other : ∀ i, H i → i≠x → i≠y → w i=u) :
    rows H w = 1+t+u*((size H:Rat)-2) ∧
    rows H (fun i => sq (w i)) = 1+sq t+sq u*((size H:Rat)-2) := by
  let C := exceptPair H x y
  have sizeC : (size C:Rat) = (size H:Rat)-2 := by
    have h := exceptSum hx hy ne (fun _ => 1)
    rw [qConst,qConst] at h
    unfold C
    grind
  have a (i : V) (p : C i) : w i=u := other i p.1.1 p.1.2 p.2
  have b (i : V) (p : C i) : sq (w i) = sq u := congrArg sq (a i p)
  constructor
  · rw [exceptSum hx hy ne,wx,wy,qEq a,qConst,sizeC]
    grind
  · rw [exceptSum hx hy ne,wx,wy,qEq b,qConst,sizeC]
    rw [show sq 1=1 by decide +kernel]
    grind

theorem tierMass (split : IsSplit W H B) (r : Int) (R : Rat) (w : V → Rat)
    (hx : H x) (hy : H y) (ne : x≠y) (wx : w x=1) (wy : w y=t)
    (other : ∀ i, H i → i≠x → i≠y → w i=u) (eqn : t*q=u) :
    let d:=((size W-size H*r:Int):Rat)*R
    let z₀:=slackRow B r R w x
    let z₁:=slackRow B r R w y
    rows H (slackRow B r R w) = u*d+(1-u)*z₀+(1-q)*z₁ := by
  intro d z₀ z₁
  let C := exceptPair H x y
  let f := fun i => (gapAt B r i:Rat) * R
  have h (i : V) : slackRow B r R w i = w i*f i := Rat.mul_assoc _ _ _
  have d₀ : rows H f = d := by
    unfold f gapAt d
    rw [qRight,qCast,onSub,split.total,onConst]
  have b (i : V) (p : C i) : slackRow B r R w i = u*f i := by
    rw [h,other i p.1.1 p.1.2 p.2]
  have a : z₀=f x := by unfold z₀; rw [h,wx,Rat.one_mul]
  have c : q*z₁=u*f y := by
    unfold z₁
    rw [h,wy,←Rat.mul_assoc,Rat.mul_comm q t,eqn]
  rw [exceptSum hx hy ne,qEq b,qMul]
  rw [exceptSum hx hy ne] at d₀
  change u*rows C f + z₁ + z₀ = _
  rw [←d₀,a]
  grind

end FixGraph.Front.Replacement
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.tierMass
