/- Derived from SlotFinish.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760SlotMass
noncomputable section
open Classical
namespace FixGraph.Front.Replacement
open FixGraph.Front.Inversion
set_option maxHeartbeats 5100000
set_option maxRecDepth 60000

variable {V U : Type} [Space V] [Space U] {G : Graph V}
variable {P Q A L H O T W skip : V → Prop} {B : V → V → Prop}
variable {m d : V → Int} {f : V × U → V} {r : Int}

variable {ρ : Rat}

omit [Space V] in
theorem mixedAway (heavy : HasHeavy G P L W) {i : V} (li : L i) (v : V)
    (b : mixedBlocks G P L B i v) : ¬W v := by
  rw [mixedBlocks,if_pos li] at b
  intro w
  obtain ⟨j,pj,nj,a⟩ := heavy v w
  exact nj ((b.2 j pj a).symm ▸ li)

theorem slotPositive (pr : 0 ≤ ρ) {i : V} (h : 0 < slotMass G P O W A B f ρ i) (x : V) :
    0 ≤ slotFlow G P O W A B f i x :=
  offerMeanNN (O:=duoOffer slotLead (slotExtra G O W f)) (slotLawValid pr h) x

/-- A fixed realized service and a strict bound on its actual slot
score suffice to refute the size r+1 demand. No sample is postselected. -/
theorem slotFinish (service : OfferedService G P O W skip m d f)
    (bound : cap G (allV V) r) (frame : Frame G P r) (prescribed : Free G (allV V) A)
    (total : size A+size Q=r+1) (pa : 0 < size A) (pu : 0 < num U)
    (heavy : HasHeavy G P L W) (joint : ∀ i, I (P i)=I (H i)+I (L i))
    (split : IsSplit W H B) (sub : ∀ i, Q i → P i) (req : ∀ i, T i → Q i)
    (idle : ∀ i, O i ↔ Q i ∧ ¬T i)
    (light : ∀ i, O i → L i ∧ ∀ y, A y → ¬G.adj i y)
    (pr : 0 ≤ ρ)
    (ready : ∀ i, T i → 0 < slotMass G P O W A (mixedBlocks G P L B) f ρ i)
    (cheap : conflictScore G P A (mixedBlocks G P L B) T
      (slotFlow G P O W A (mixedBlocks G P L B) f) < 2) : False := by
  have one : OneLight G O W := by
    intro x i j wx oi oj a b
    exact oneFromHeavy frame (fun i => (jointFacts joint i).1) heavy x i j wx
      (light i oi).1 (light j oj).1 a b
  have realized := slotDuo service joint split one sub req idle light
  obtain ⟨x,_⟩ := someP pa
  obtain ⟨u,_⟩ := someP (P:=allV U) (by rw [allSize]; exact pu)
  have h := realized.limit (x,u) bound frame.free prescribed heavy joint split
    (fun i hi => slotLawValid pr (ready i hi)) cheap
  omega

end FixGraph.Front.Replacement
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.slotFinish
