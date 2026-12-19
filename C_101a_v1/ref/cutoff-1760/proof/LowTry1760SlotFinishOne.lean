/- Derived from SlotFinishOne.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760SlotPlan
import LowTry1760FlowPair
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

variable {x : V} {K : Int}

def singleReady (G : Graph V) (P L W skip : V → Prop) (x : V)
    (H : V → V → Prop) (n : Nat) (v : Row) (B u : Rat) (K : Int)
    (l : V → Rat) (m d : V → Int) (f : V × U → V) (α : Rat) :=
  let X := fun t => t=x
  ReadyOffers G P L (specials G L P X) (drawn G P L P X) (resting G L P X) W X skip H
    m d f (rowService G P W n v 1 v.p1 l) α (n:Rat)⁻¹ (singleQ v B u K)

def singleTerms (G : Graph V) (P L W : V → Prop) (x : V)
    (H : V → V → Prop) (n : Nat) (f : V × U → V) (α δ y : Rat) :=
  let X := fun t => t=x
  let O := resting G L P X
  let N := available G X H (servedRatio G P O W f) (n:Rat)⁻¹
  let R := rawSlots G P L O W X H f α
  scaledTerms (drawn G P L P X) (specials G L P X) N δ y (rawMatrix G P L H R)

theorem SinglePlan.settle (c : SinglePlan G P L W skip x H n v B u K l m d f α)
    (a : Pressure G P L W A H n prev i B u v k l F)
    (hr : 1760 ≤ n) (frame : Frame G P (n:Int)) (bound : cap G (allV V) (n:Int))
    (need : Needed G P L (fun t => t=x) P (n:Int))
    (limit : rows (resting G L P (fun t => t=x)) (fun b => rows (fun t => t=x) (F b)) ≤ z)
    (pd : 0 < δ) (py : 0 < y)
    (base : ∀ b, heavyLabels P L b →
      δ ≤ available G (fun t => t=x) H (servedRatio G P (resting G L P (fun t => t=x)) W f)
        (n:Rat)⁻¹ b)
    (light : ∀ b, specials G L P (fun t => t=x) b →
      y ≤ (size (safeList G (fun t => t=x) (sole G P) b):Rat)*(n:Rat)⁻¹)
    (price : singleReady G P L W skip x H n v B u K l m d f α →
      singleTerms G P L W x H n f α δ y + remnant v (1/1760) 1 v.p1 z < δ) : False := by
  have jp : ((1:Rat)=1 ∧ v.p1=v.p1) ∨ ((1:Rat)=2 ∧ v.p1=v.p2) := Or.inl ⟨rfl,rfl⟩
  exact a.settle hr frame bound need jp c.block c.run (a.serviceCap hr frame jp) c.alloc.fee
    limit pd py (fun b lb => base b lb.1) light price

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.SinglePlan.settle
