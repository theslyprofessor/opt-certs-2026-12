/- Derived from SlotMass.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760SlotExposure
import LowTry1760FlowActual
noncomputable section
open Classical
namespace FixGraph.Front.Replacement
open FixGraph.Front.Inversion
set_option maxHeartbeats 5100000
set_option maxRecDepth 60000

variable {V U : Type} [Space V] [Space U] {G : Graph V}
variable {P Q A L H O T W skip : V → Prop} {B : V → V → Prop}
variable {m d : V → Int} {f : V × U → V} {r : Int}

variable {R ρ : Rat}

def slotMass (G : Graph V) (P O W A : V → Prop) (B : V → V → Prop)
    (f : V × U → V) (ρ : Rat) (i : V) :=
  (size (choices G P O W A B f i):Rat)*ρ

def slotFlow (G : Graph V) (P O W A : V → Prop) (B : V → V → Prop)
    (f : V × U → V) :=
  offerMean (duoOffer slotLead (slotExtra G O W f)) (slotLaw G P O W A B f)

theorem listNonempty {i : V} (pos : 0 ≤ ρ) (h : 0 < slotMass G P O W A B f ρ i) :
    0 < size (choices G P O W A B f i) := by
  apply Rat.intCast_pos.mp
  unfold slotMass at h
  apply Classical.byContradiction
  intro bad
  have c := Rat.mul_nonneg
    (show 0 ≤ -(size (choices G P O W A B f i):Rat) by grind) pos
  grind

theorem slotLawValid {i : V} (pos : 0 ≤ ρ) (h : 0 < slotMass G P O W A B f ρ i) :
    BundleLaw (slotLaw G P O W A B f i) :=
  uniformLaw (listNonempty pos h)

theorem slotFlowEq {i : V} (pos : 0 ≤ ρ) (h : 0 < slotMass G P O W A B f ρ i) (x : V) :
    rawFlow (slotMass G P O W A B f ρ) (slotFlow G P O W A B f) i x =
      (size (supplies G P O W A B f i x):Rat)*ρ := by
  let C := choices G P O W A B f i
  let S := fun a => duoOffer slotLead (slotExtra G O W f) i a x
  have eqn : slotFlow G P O W A B f i x = (size (supplies G P O W A B f i x):Rat)/(size C:Rat) :=
    uniformCount C S
  have c : 0 < (size C:Rat) := Rat.intCast_pos.mpr (listNonempty pos h)
  rw [rawFlow,eqn]
  change (size C:Rat)*ρ*((size (supplies G P O W A B f i x):Rat)/(size C:Rat)) = _
  rw [Rat.mul_comm (size C:Rat),Rat.mul_assoc,Rat.mul_comm (size C:Rat),
    Rat.div_mul_cancel (by grind),Rat.mul_comm]

theorem slotMassLower (G : Graph V) (P O W A : V → Prop) (B : V → V → Prop)
    (f : V × U → V) (pos : 0 ≤ ρ) (unit : (num U:Rat)*ρ=R) (i : V) :
    (size (safeList G A B i):Rat)*R -
      (size (unserved G P O W B f i):Rat)*ρ ≤ slotMass G P O W A B f ρ i := by
  have c := Rat.intCast_le_intCast.mpr (listAvailable G P O W A B f i)
  rw [Rat.intCast_add,Rat.intCast_mul] at c
  have h := Rat.mul_le_mul_of_nonneg_right c pos
  rw [←unit]
  unfold slotMass
  grind

end FixGraph.Front.Replacement
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.slotMassLower
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.slotFlowEq
