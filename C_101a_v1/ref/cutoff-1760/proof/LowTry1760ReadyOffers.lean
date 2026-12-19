/- Derived from ReadyOffers.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760TouchOffer
import LowTry1760SlotFocus
import LowTry1760SlotFinish
noncomputable section
open Classical Private617
namespace FixGraph.Front.Inversion
open FixGraph.Front.Replacement
set_option maxHeartbeats 6400000
set_option maxRecDepth 60000

variable {V U : Type} [Space V] [Space U] {G : Graph V}
variable {P L S T O W X skip : V → Prop} {B : V → V → Prop}
variable {R ρ Q j : Rat} {m d : V → Int} {M v : V → Rat} {f : V × U → V}

def rawSlots (G : Graph V) (P L O W X : V → Prop) (B : V → V → Prop)
    (f : V × U → V) (ρ : Rat) :=
  rawFlow (slotMass G P O W X (mixedBlocks G P L B) f ρ)
    (slotFlow G P O W X (mixedBlocks G P L B) f)

structure ReadyOffers (G : Graph V) (P L S T O W X skip : V → Prop) (B : V → V → Prop)
    (m d : V → Int) (f : V × U → V) (M : V → Rat) (ρ R Q : Rat) : Prop where
  slots : Slots G P O W skip T (mixedBlocks G P L B) m d f
  pr : 0 ≤ ρ
  unit : (num U:Rat)*ρ=R
  ready : ∀ i, T i → 0 < slotMass G P O W X (mixedBlocks G P L B) f ρ i
  sub : ∀ i, S i → T i
  light : ∀ i, S i → L i
  direct : ∀ i, T i → L i → S i
  weights : ∀ i, L i → 0 ≤ M i
  total : rows L M ≤ Q
  idle : ∀ i, O i → L i ∧ 0 ≤ m i ∧ (m i:Rat) ≤ (num U:Rat)*M i

def earned (S : V → Prop) (v : V → Rat) (j : Rat) (i : V) := if S i then j else v i

def assignedRate (L S : V → Prop) (M v : V → Rat) (j : Rat) (i : V) :=
  if L i then (if S i then j else M i) else v i

variable (z : ReadyOffers G P L S T O W X skip B m d f M ρ R Q)
include z

theorem ReadyOffers.flow (heavy : HasHeavy G P L W) :
    LightFlow G P L S T B (rawSlots G P L O W X B f ρ) M R Q := by
  refine ⟨z.sub,z.light,fun i x ti => slotRawNN z.pr (z.ready i ti) x,
    fun i si => z.slots.focus z.pr z.unit (z.sub i si) (z.ready i (z.sub i si))
      (mixedAway heavy (z.light i si)), z.weights,z.total,?_⟩
  apply z.slots.columnBill z.pr z.unit z.ready
  · intro i _
    unfold ordinaryMask
    split <;> grind
  · intro l _
    unfold baseWeight
    split
    · exact z.weights l (by assumption)
    · grind
  · intro i ti
    unfold baseWeight ordinaryMask
    by_cases li : L i
    · rw [if_pos li,if_pos (z.direct i ti li)]
      exact z.weights i li
    rw [if_neg li]
    split <;> grind
  intro i oi
  obtain ⟨li,lo,hi⟩ := z.idle i oi
  rw [baseWeight,if_pos li]
  exact ⟨lo,hi⟩

theorem ReadyOffers.weighted (vv : ∀ i, P i → 0 ≤ v i ∧ v i ≤ 1)
    (jj : 0 ≤ j ∧ j ≤ 1) :
    ∀ l x, P l → mixedBlocks G P L B l x →
    rows T (fun i => earned S v j i * rawSlots G P L O W X B f ρ i x) ≤
      assignedRate L S M v j l * R := by
  apply z.slots.columnBill z.pr z.unit z.ready
  · intro i ti
    unfold earned
    split
    · exact jj
    · exact vv i (z.slots.direct i ti)
  · intro l pl
    unfold assignedRate
    by_cases li : L l
    · rw [if_pos li]
      split
      · exact jj.1
      · exact z.weights l li
    rw [if_neg li]
    exact (vv l pl).1
  · intro i ti
    by_cases li : L i
    · simp only [assignedRate,earned,if_pos li,if_pos (z.direct i ti li)]
      exact Rat.le_refl
    have si : ¬S i := fun p => li (z.light i p)
    simp only [assignedRate,earned,if_neg li,if_neg si]
    exact Rat.le_refl
  intro i oi
  obtain ⟨li,lo,hi⟩ := z.idle i oi
  have si : ¬S i := fun p => z.slots.idle i oi (z.sub i p)
  rw [assignedRate,if_pos li,if_neg si]
  exact ⟨lo,hi⟩

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.ReadyOffers.flow
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.ReadyOffers.weighted
