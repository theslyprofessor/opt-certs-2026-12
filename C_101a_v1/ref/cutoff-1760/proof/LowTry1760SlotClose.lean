/- Derived from SlotClose.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760SlotBridge
import LowTry1760SlotFocus
import LowTry1760FlowDone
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

variable {extra : Rat}

/-- The actual service remains fixed throughout both charges.
The second premise is about the weighted matrix of raw flows before
division by any artificial list sizes. -/
theorem Needed.close (need : Needed G P L X Q r)
    (bound : cap G (allV V) r) (frame : Frame G P r) (subL : ∀ i, L i → P i)
    (heavy : HasHeavy G P L W) (split : IsSplit W (heavyLabels P L) H)
    (service : OfferedService G P (resting G L Q X) W skip m d f)
    (pu : 0 < num U) (pr : 0 ≤ α) (unit : (num U:Rat)*α=ρ)
    (pd : 0 < δ) (py : 0 < y)
    (base : ∀ i, required P L Q i →
      δ ≤ available G X H (servedRatio G P (resting G L Q X) W f) ρ i)
    (light : ∀ i, specials G L Q X i → y ≤ (size (safeList G X (sole G P) i):Rat)*ρ) :
    let O := resting G L Q X
    let T := drawn G P L Q X
    let S := specials G L Q X
    let N := available G X H (servedRatio G P O W f) ρ
    let C := mixedBlocks G P L H
    let σ := slotMass G P O W X C f α
    let F := slotFlow G P O W X C f
    let selected := Slots G P O W skip T C m d f
    let ready := ∀ i, T i → 0 < σ i
    (selected → ready → (∀ i v, T i → C i v → W v → δ ≤ σ i) →
      δ*rows T (fun i => hazard G X (F i)) ≤ extra) →
    (selected → ready → scaledTerms T S N δ y (flowCost G P C (rawFlow σ F))+extra < δ) →
    False := by
  intro O T S N C σ F selected ready unary joint
  have s := need.slots subL heavy split service
  obtain ⟨a,b,c⟩ := mixedFloors heavy pu unit pd py base light
  have nn (i x : V) (ti : T i) : 0 ≤ F i x := slotPositive pr (a i ti) x
  exact need.conflict bound frame subL heavy split service pu pr a
    (passedOffers nn pd c (unary s a b) (joint s a))

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Needed.close
