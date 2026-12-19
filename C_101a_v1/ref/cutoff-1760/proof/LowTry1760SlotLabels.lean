/- Derived from SlotLabels.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760SlotFinish
import LowTry1760PairMass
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

/-- Required heavy labels and special light labels are sampled.
The remaining required light labels take replacements or their pivots. -/
def drawn (G : Graph V) (P L Q X : V → Prop) (i : V) :=
  required P L Q i ∨ specials G L Q X i

def resting (G : Graph V) (L Q X : V → Prop) (i : V) :=
  L i ∧ Q i ∧ ∀ x, X x → ¬G.adj x i

omit [Space V] in
theorem drawnSub (i : V) (a : drawn G P L Q X i) : Q i :=
  a.elim (fun u => u.2) (fun u => u.2.1)

omit [Space V] in
theorem drawnMain (i : V) (a : drawn G P L Q X i) (b : ¬specials G L Q X i) :
    required P L Q i := a.resolve_right b

omit [Space V] in
theorem drawnRest (sub : ∀ i, Q i → P i) (G : Graph V) (L X : V → Prop) (i : V) :
    resting G L Q X i ↔ Q i ∧ ¬drawn G P L Q X i := by
  constructor
  · rintro ⟨li,qi,f⟩
    refine ⟨qi,?_⟩
    rintro (h|⟨_,_,x,a,e⟩)
    · exact h.1.2 li
    · exact f _ a e
  · rintro ⟨qi,u⟩
    have li : L i := by
      apply Classical.byContradiction
      intro n
      exact u (Or.inl ⟨⟨sub i qi,n⟩,qi⟩)
    exact ⟨li,qi,fun x a e => u (Or.inr ⟨li,qi,x,a,e⟩)⟩

theorem Needed.slots (need : Needed G P L X Q r) (subL : ∀ i, L i → P i)
    (heavy : HasHeavy G P L W) (split : IsSplit W (heavyLabels P L) H)
    (service : OfferedService G P (resting G L Q X) W skip m d f) :
    Slots G P (resting G L Q X) W skip (drawn G P L Q X) (mixedBlocks G P L H) m d f :=
  actualSlots service heavy (labelCut subL) split need.labels drawnSub
    (drawnRest need.labels G L X) (fun _ t => t.1)

theorem Needed.conflict (need : Needed G P L X Q r)
    (bound : cap G (allV V) r) (frame : Frame G P r) (subL : ∀ i, L i → P i)
    (heavy : HasHeavy G P L W) (split : IsSplit W (heavyLabels P L) H)
    (service : OfferedService G P (resting G L Q X) W skip m d f)
    (pu : 0 < num U) (pr : 0 ≤ α)
    (ready : ∀ i, drawn G P L Q X i →
      0 < slotMass G P (resting G L Q X) W X (mixedBlocks G P L H) f α i)
    (cheap : conflictScore G P X (mixedBlocks G P L H) (drawn G P L Q X)
      (slotFlow G P (resting G L Q X) W X (mixedBlocks G P L H) f) < 2) : False := by
  have pa : 0 < size X := by have := need.sizeX; omega
  exact slotFinish service bound frame need.points need.total pa pu heavy (labelCut subL) split
    need.labels drawnSub (drawnRest need.labels G L X)
    (fun _ t => ⟨t.1,fun x a e => t.2.2 x a (G.sym e)⟩) pr ready cheap

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Needed.slots
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Needed.conflict
