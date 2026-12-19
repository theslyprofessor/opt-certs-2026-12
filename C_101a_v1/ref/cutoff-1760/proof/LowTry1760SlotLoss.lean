/- Derived from SlotLoss.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760ActiveLists
noncomputable section
open Classical
namespace FixGraph.Front.Replacement
open FixGraph.Front.Inversion
set_option maxHeartbeats 5100000
set_option maxRecDepth 60000

variable {V U : Type} [Space V] [Space U] {G : Graph V}
variable {P Q A L H O T W skip : V → Prop} {B : V → V → Prop}
variable {m d : V → Int} {f : V × U → V} {r : Int}

def rejected (G : Graph V) (P O W : V → Prop) (f : V × U → V) (a : V × U) :=
  active G O W a.1 ∧ P (f a)

def unserved (G : Graph V) (P O W : V → Prop) (B : V → V → Prop) (f : V × U → V)
    (i : V) (a : V × U) := B i a.1 ∧ rejected G P O W f a

/-- Only rejected atoms consume pivot slots. The charged union can have
size at most the total slot quota reserved in ordinary rows. -/
theorem rejectedCount (service : OfferedService G P O W skip m d f)
    (sub : ∀ i, O i → P i) :
    size (rejected G P O W f) ≤ onS O d := by
  let S := fun a : V × U => active G O W a.1
  have back : size (rejected G P O W f) ≤ size (fun a => S a ∧ O (f a)) := by
    apply sizeMono
    rintro a ⟨ac,pa⟩
    obtain ⟨i,oi,e,h⟩ := service.fit a ac
    refine ⟨ac,?_⟩
    rcases h with u|u
    · exact (missedOutside e u pa).elim
    · rw [u]
      exact oi
  rw [←recount] at back
  apply Int.le_trans back
  apply onMono
  intro i oi
  have h := service.loads i
  rw [slotCapacity,if_pos (sub i oi)] at h
  exact h

/-- Summing atoms over disjoint labels counts each eligible atom once. -/
theorem countOnce {A : V → V × U → Prop} {X : V × U → Prop}
    (disjoint : ∀ i j x, T i → T j → B i x → B j x → i=j)
    (sub : ∀ i a, T i → A i a → B i a.1 ∧ X a) :
    onS T (fun i => size (A i)) ≤ size X := by
  unfold size
  rw [onSum]
  apply mono
  intro a
  rw [onI]
  by_cases p : X a
  · rw [pos p]
    exact szLeOne fun i j u v =>
      disjoint i j a.1 u.1 v.1 (sub i a u.1 u.2).1 (sub j a v.1 v.2).1
  · have e (i : V) : ¬ (T i ∧ A i a) := fun g => p (sub i a g.1 g.2).2
    unfold size
    rw [eq (fun i => neg (e i)),const,Int.mul_zero,neg p]
    exact Int.le_refl _

theorem unservedBound (service : OfferedService G P O W skip m d f)
    (sub : ∀ i, O i → P i) (split : IsSplit W H B) :
    onS H (fun i => size (unserved G P O W B f i)) ≤ onS O d :=
  Int.le_trans (countOnce (B:=B) (T:=H) (A:=unserved G P O W B f) (X:=rejected G P O W f)
    (fun _ _ _ hi hj bi bj => split.unique hi hj bi bj)
    (fun _ _ _ h => h)) (rejectedCount service sub)

theorem listAvailable (G : Graph V) (P O W A : V → Prop) (B : V → V → Prop)
    (f : V × U → V) (i : V) :
    num U * size (safeList G A B i) ≤
      size (choices G P O W A B f i)+size (unserved G P O W B f i) := by
  rw [←sizePairs]
  unfold size
  rw [←add]
  apply mono
  intro a
  by_cases safe : safeList G A B i a.1
  · rw [pos safe]
    by_cases p : usable G P O W f a
    · rw [pos (show choices G P O W A B f i a from ⟨safe,p⟩)]
      have := nn (unserved G P O W B f i a)
      omega
    · have h : rejected G P O W f a := by
        unfold usable at p
        unfold rejected
        grind
      rw [pos (show unserved G P O W B f i a from ⟨safe.1,h⟩)]
      have := nn (choices G P O W A B f i a)
      omega
  · rw [neg safe]
    exact Int.add_nonneg (nn _) (nn _)

theorem listFull {i : V} (light : L i)
    (heavy : HasHeavy G P L W)
    (B : V → V → Prop) (f : V × U → V) (A O : V → Prop) :
    size (choices G P O W A (mixedBlocks G P L B) f i) =
      num U * size (safeList G A (sole G P) i) := by
  rw [←sizePairs]
  apply szEq
  intro a
  have eqn : mixedBlocks G P L B i = sole G P i := if_pos light
  constructor
  · intro h
    refine ⟨?_,h.1.2⟩
    rw [←eqn]
    exact h.1.1
  · intro h
    refine ⟨⟨?_,h.2⟩,?_⟩
    · rw [eqn]; exact h.1
    · intro ac
      obtain ⟨j,pj,n,adj⟩ := heavy a.1 ac.1
      have e := h.1.2 j pj adj
      exact (n (e.symm ▸ light)).elim

end FixGraph.Front.Replacement
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.unservedBound
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.listAvailable
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.listFull
