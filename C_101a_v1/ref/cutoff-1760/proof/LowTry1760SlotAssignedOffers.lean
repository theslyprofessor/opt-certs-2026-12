/- Derived from SlotAssignedOffers.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760SlotFinishOne
import LowTry1760SevenAssigned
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

variable {x x₀ : V} {K : Int} {E extra : Rat}

theorem SinglePlan.assignedOffers (c : SinglePlan G P L W skip x H n v B u K l m d f α)
    (o : singleReady G P L W skip x H n v B u K l m d f α)
    (hx : heavyLabels P L x₀) (pd : 0 < δ) (de : δ ≤ E) (py : 0 < y)
    (short : ∀ b, heavyLabels P L b →
      δ ≤ available G (fun t => t=x) H (servedRatio G P (resting G L P (fun t => t=x)) W f)
        (n:Rat)⁻¹ b)
    (other : ∀ b, heavyLabels P L b → b≠x₀ →
      E ≤ available G (fun t => t=x) H (servedRatio G P (resting G L P (fun t => t=x)) W f)
        (n:Rat)⁻¹ b)
    (test : ∀ s, SevenCaps s (Replacement.budget v B u K) (1/1760) (margin v B u K)
      (lastX v B u K) K (singleQ v B u K) (singleLand v B u K) v.a
      (singleC v B u K) (singleW v B u K) true →
      s.cost E E E E δ y+extra < δ) :
    singleTerms G P L W x H n f α δ y + extra < δ := by
  dsimp only [singleReady] at o
  unfold singleTerms
  apply o.assignedOffers c.alloc c.one c.count hx c.bill c.lamp pd de py
    (fun i ti si _ => short i (drawnMain i ti si).1)
    (fun i ti si ne => other i (drawnMain i ti si).1 ne)
  rw [c.label]
  exact test

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.SinglePlan.assignedOffers
