/- Derived from BlockedService.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760ReserveSlot
noncomputable section
open Classical
namespace FixGraph.Front.Replacement
set_option maxHeartbeats 4900000
set_option maxRecDepth 60000

variable {V U : Type} [Space V] [Space U]
variable {G : Graph V} {P O W skip : V → Prop}
variable {d m : V → Int}

/-- The rank still counts the original missed list, including blocked
positions. Available columns alone need not respect the original order. -/
theorem slotFunds (free : Free G (allV V) P) (subO : ∀ i, O i → P i)
    (oneLight : OneLight G O W) (paid : BlockedPrefixes G P O W skip (num U) m d) :
    let S := fun a : V × U => active G O W a.1
    let Q := fun a : V × U => reserveSlot G P O skip a.1
    let rank := fun a : V × U => size (columns G P O a.1)
    ∀ b, S b → size (earlier S Q rank b) ≤ onS (Q b) (slotCapacity G P O m d) := by
  intro S Q rank b sb
  obtain ⟨wx,i,li,edge⟩ := sb
  have here : ∀ z, Q b z ↔ offeredList G P skip i b.1 z ∨ z=i :=
    slotAt oneLight wx li edge
  have cost : onS (Q b) (slotCapacity G P O m d) =
      size (offeredList G P skip i b.1) * m i+d i := slotTotal subO oneLight wx li edge skip m d
  have inc : size (earlier S Q rank b) ≤
      size (fun a : V × U => through G P W i b.1 a.1) := by
    apply sizeMono
    intro a ha
    have wa : W a.1 := ha.1.1
    have supports : G.adj a.1 i := by
      rcases ha.2.2 with same | ⟨z,u,v⟩
      · rw [same]
        exact edge
      · obtain ⟨j,lj,ej,t⟩ := u
        have left := slotRow free (subO j lj) t
        have right := slotRow free (subO i li) ((here z).mp v)
        have ji := right.2 j (subO j lj) left.1
        rw [←ji]
        exact ej
    have h : size (columns G P O a.1) ≤ size (columns G P O b.1) := ha.2.1
    rw [szEq (columnsAt oneLight wa li supports),szEq (columnsAt oneLight wx li edge)] at h
    exact ⟨wa,supports,h⟩
  rw [sizePairs] at inc
  rw [cost]
  exact Int.le_trans inc (paid i b.1 li wx edge)

structure OfferedService (G : Graph V) (P O W skip : V → Prop)
    (m d : V → Int) (f : V × U → V) : Prop where
  fit : ∀ a, active G O W a.1 → reserveSlot G P O skip a.1 (f a)
  loads : ∀ z, occupancy (fun a => active G O W a.1) f z ≤ slotCapacity G P O m d z

theorem serveBlocked (free : Free G (allV V) P) (subO : ∀ i, O i → P i)
    (oneLight : OneLight G O W) (nn : ∀ i, O i → 0 ≤ m i)
    (spare : ∀ i, P i → 0 ≤ d i) (paid : BlockedPrefixes G P O W skip (num U) m d) :
    ∃ f : V × U → V, OfferedService G P O W skip m d f := by
  let S := fun a : V × U => active G O W a.1
  let Q := fun a : V × U => reserveSlot G P O skip a.1
  let rank := fun a : V × U => size (columns G P O a.1)
  have non (z : V) : 0 ≤ slotCapacity G P O m d z := by
    unfold slotCapacity
    split
    · exact spare z (by assumption)
    · apply nonneg
      intro i
      unfold rowVector
      by_cases li : O i
      · rw [pos li,Int.one_mul]
        exact Int.mul_nonneg (nn i li) (FixGraph.nn _)
      · simp [neg li]
  obtain ⟨f,ok,bill⟩ := greedyService S Q rank (slotCapacity G P O m d)
    Prod.fst non (slotFunds free subO oneLight paid)
  exact ⟨f,ok,bill⟩

end FixGraph.Front.Replacement
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.serveBlocked
