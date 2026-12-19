/- Derived from ActiveLists.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760DuoOffer
import LowTry1760BlockedService
import LowTry1760UniformChoices
noncomputable section
open Classical
namespace FixGraph.Front.Replacement
open FixGraph.Front.Inversion
set_option maxHeartbeats 5100000
set_option maxRecDepth 60000

variable {V U : Type} [Space V] [Space U] {G : Graph V}
variable {P Q A L H O T W skip : V → Prop} {B : V → V → Prop}
variable {m d : V → Int} {f : V × U → V} {r : Int}

def usable (G : Graph V) (P O W : V → Prop) (f : V × U → V) (a : V × U) :=
  active G O W a.1 → ¬P (f a)

def safeList (G : Graph V) (A : V → Prop) (B : V → V → Prop) (i x : V) :=
  B i x ∧ ∀ y, A y → ¬G.adj x y

def choices (G : Graph V) (P O W A : V → Prop) (B : V → V → Prop)
    (f : V × U → V) (i : V) (a : V × U) :=
  safeList G A B i a.1 ∧ usable G P O W f a

def slotLead (_ : V) (a : V × U) := a.1

def slotExtra (G : Graph V) (O W : V → Prop) (f : V × U → V) (_ : V) (a : V × U) :=
  if active G O W a.1 then f a else a.1

def slotLaw (G : Graph V) (P O W A : V → Prop) (B : V → V → Prop) (f : V × U → V) :=
  fun i => uniformList (choices G P O W A B f i)

theorem slotLegal (service : OfferedService G P O W skip m d f)
    (sub : ∀ i, O i → P i) {a : V × U} (ok : usable G P O W f a)
    (act : active G O W a.1) :
    ∃ i, O i ∧ G.adj a.1 i ∧ offeredList G P skip i a.1 (f a) := by
  obtain ⟨i,oi,edge,h⟩ := service.fit a act
  rcases h with hp|e
  · exact ⟨i,oi,edge,hp⟩
  · exact (ok act (e.symm ▸ sub i oi)).elim

/-- Service and the membership of each list imply the full bundle
invariants before any pricing or interpolation. -/
theorem slotDuo (service : OfferedService G P O W skip m d f)
    (joint : ∀ i, I (P i)=I (H i)+I (L i)) (split : IsSplit W H B)
    (oneLight : OneLight G O W) (sub : ∀ i, Q i → P i) (req : ∀ i, T i → Q i)
    (idle : ∀ i, O i ↔ Q i ∧ ¬T i)
    (light : ∀ i, O i → L i ∧ ∀ y, A y → ¬G.adj i y) :
    Duo G P L Q A T B slotLead (slotExtra G O W f)
      (slotLaw G P O W A (mixedBlocks G P L B) f) := by
  have op (i : V) (oi : O i) := sub i ((idle i).mp oi).1
  refine ⟨sub,fun i qi nt => light i ((idle i).mpr ⟨qi,nt⟩),?_,?_,?_⟩
  · intro i a _ hp
    exact (uniformActive hp).1.1
  · intro i a _ hp ne
    have u := (uniformActive hp).2
    unfold slotExtra slotLead at ne ⊢
    split
    · rename_i act
      obtain ⟨j,_,_,miss⟩ := slotLegal service op u act
      exact ⟨fun e => miss.1.2 (G.sym e),j,miss.1.1⟩
    · rename_i no
      rw [if_neg no] at ne
      exact (ne rfl).elim
  · intro i k a qi nt tk hp adj
    have oi := (idle i).mpr ⟨qi,nt⟩
    have main : mixedBlocks G P L B k a.1 := (uniformActive hp).1.1
    have leak := G.sym adj
    have wx : W a.1 := by
      by_cases lk : L k
      · rw [mixedBlocks,if_pos lk] at main
        have e := main.2 i (sub i qi) leak
        exact (nt (e.symm ▸ tk)).elim
      · rw [mixedBlocks,if_neg lk] at main
        exact split.inside ((jointFacts joint k).2.2 (sub k (req k tk)) lk) main
    have act : active G O W a.1 := ⟨wx,i,oi,leak⟩
    obtain ⟨j,oj,ej,q⟩ := slotLegal service op (uniformActive hp).2 act
    have ji := oneLight a.1 j i wx oj oi ej leak
    rw [slotExtra,if_pos act,←ji]
    exact q.1.1

end FixGraph.Front.Replacement
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.slotDuo
