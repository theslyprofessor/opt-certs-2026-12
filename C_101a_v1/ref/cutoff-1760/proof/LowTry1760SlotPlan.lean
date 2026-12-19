/- Derived from SlotPlan.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760SlotSingle
import LowTry1760SlotSettle
import LowTry1760FullBlocks
noncomputable section
open Classical
namespace FixGraph.Front.Extension
open Replacement Inversion
set_option maxHeartbeats 5200000
set_option maxRecDepth 65000

variable {V U : Type} [Space V] [Space U] {G : Graph V}
variable {P Q X L W skip : V → Prop} {H : V → V → Prop}
variable {m d : V → Int} {f : V × U → V} {r : Int}
variable {ρ α δ y : Rat}

open Private617

variable {n i prev : Nat} {B u j p D z capM : Rat} {v : Row} {k : V → Int}
variable {l M : V → Rat} {A : V → V → Prop} {F : V → V → Rat}


structure SinglePlan (G : Graph V) (P L W skip : V → Prop) (x : V)
    (H : V → V → Prop) (n : Nat) (v : Row) (B u : Rat) (K : Int)
    (l : V → Rat) (m d : V → Int) (f : V × U → V) (α : Rat) : Prop where
  block : Blocking G P (resting G L P (fun t => t=x)) (fun t => t=x) skip (n:Rat)⁻¹ l
  run : PaidRun G P L P (fun t => t=x) W skip (rowService G P W n v 1 v.p1 l)
    m d f α (n:Rat)⁻¹ (singleCost v B u K - max 0 (-widthDelta W n K))
  alloc : Allocation G P L (heavyLabels P L) W (specials G L P (fun t => t=x)) H
    (rowService G P W n v 1 v.p1 l) (n:Int) (n:Rat)⁻¹ (Replacement.budget v B u K)
    (1/1760) (margin v B u K) (lastX v B u K) (touchBeta v B u K) v.a (sq v.a+1/1760)
    (singleQ v B u K) (load v (1/1760) 1 v.p1).cap (room v B u K)
  one : size (specials G L P (fun t => t=x)) ≤ 1
  label : size (heavyLabels P L) = K
  count : 2 ≤ size (heavyLabels P L)
  bill : fullCross G P L (specials G L P (fun t => t=x)) H (rowService G P W n v 1 v.p1 l)
    (n:Rat)⁻¹ ≤ singleC v B u K
  lamp : oneTouch (touchBeta v B u K) (lastX v B u K) (margin v B u K) v.a (1/1760)
    (size (heavyLabels P L):Rat) (Replacement.budget v B u K) +
    (sq v.a+1/1760)*singleQ v B u K ≤ singleW v B u K

variable {x : V}

theorem Pressure.planSingle (a : Pressure G P L W A H n prev i B u v k l F)
    (hr : 1760 ≤ n) (nv : num V = (n:Int)*n+1) (frame : Frame G P (n:Int))
    (tg : Tangents G (n:Int)) (need : Needed G P L (fun t => t=x) P (n:Int)) :
    let K := ((v.n+i:Nat):Int)
    ∃ (skip : V → Prop) (N : Nat) (m d : V → Int) (f : V × Fin N → V) (α : Rat),
      SinglePlan G P L W skip x H n v B u K l m d f α := by
  intro K
  let X := fun t => t=x
  let O := resting G L P X
  let S := specials G L P X
  have cnt : size X = 1 := sing x
  have one : size S ≤ 1 := by have bound : size S ≤ size X := need.special; omega
  have jp : ((1:Rat)=1 ∧ v.p1=v.p1) ∨ ((1:Rat)=2 ∧ v.p1=v.p2) := Or.inl ⟨rfl,rfl⟩
  obtain ⟨skip,block⟩ := a.chooseBlocking hr (O:=O) (fun _ t => t.1) X
  have pay := a.blocks (X:=X) (Q:=P) hr frame jp (by rw [cnt]; decide +kernel) block
  obtain ⟨N,m,d,f,α,run⟩ := a.assign hr nv frame jp pay
  rw [lossCap,if_pos rfl] at run
  obtain ⟨alloc,linear⟩ := a.allocate (X:=X) (Q:=P) hr frame tg jp
    (show size S ≤ 2 by omega)
  obtain ⟨labels,numH⟩ := a.labelRows frame
  have bound := alloc.completeCharge numH (j:=1) (Or.inl ⟨rfl,one⟩) linear
  rw [labels] at bound
  refine ⟨skip,N,m,d,f,α,block,run,alloc,one,labels,numH,?_,?_⟩
  · exact Rat.le_trans bound (maxBoth (singleW v B u K) _).2
  rw [labels]
  exact Rat.le_refl

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Pressure.planSingle
