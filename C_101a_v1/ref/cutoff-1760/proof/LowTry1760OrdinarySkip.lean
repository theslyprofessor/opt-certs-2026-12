/- Derived from OrdinarySkip.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760DemandLedger
import LowTry1760ReserveSlot

/-! A single blocked set for all ordinary rows, with the rounding
    of every prescribed vertex handled separately. -/
noncomputable section
open Classical FixGraph.Front.Inversion FixGraph.Front.Replacement
namespace FixGraph.Front.Extension
set_option maxHeartbeats 4700000

variable {V : Type} [Space V] {G : Graph V} {X P O skip : V → Prop}
variable {ρ b : Rat} {l : V → Rat}

private theorem reservePart (U : V → Prop) (ρ : Rat) (pb : 0 ≤ b) :
    ∃ B : V → Prop, (∀ y, B y → U y) ∧ (size B:Rat)*ρ ≤ b ∧
      (size B = size U ∨ b < ((size B:Rat)+1)*ρ) := by
  obtain ⟨k,lo,hi,fit,more⟩ := lastFits b ρ pb (sz U)
  obtain ⟨B,sub,n⟩ := trimSet lo hi
  exact ⟨B,sub,by rw [n]; exact fit,by rw [n]; exact more⟩

private theorem sizeUnionCost {U : V → Prop} {B : V → V → Prop}
    (sub : ∀ y, U y → ∃ x, X x ∧ B x y) : size U ≤ onS X (fun x => size (B x)) := by
  unfold size
  rw [onSum]
  apply mono
  intro y
  rw [onI]
  by_cases a : U y
  · obtain ⟨x,h,q⟩ := sub y a
    rw [pos a,←sing x]
    apply sizeMono (P:=fun z => z=x)
    rintro z rfl
    exact ⟨h,q⟩
  rw [neg a]
  exact sz _

private theorem restAndUsed {U B : V → Prop} (inside : ∀ y, B y → U y)
    (paid : ∀ y, B y → skip y) :
    size (fun y => U y ∧ ¬skip y)+size B ≤ size U := by
  have p : ∀ y, I (U y) = I (U y ∧ ¬skip y)+I (U y ∧ skip y) := by
    intro y
    by_cases s : skip y <;> simp [I,s]
  have a := sizeMono (P:=B) (Q:=fun y => U y ∧ skip y)
    (fun y h => ⟨inside y h,paid y h⟩)
  have := cutSize p
  omega

def leftover (G : Graph V) (P skip : V → Prop) (i x : V) :=
  fun y => (sole G P i y ∧ G.adj x y) ∧ ¬skip y

structure Blocking (G : Graph V) (P O X skip : V → Prop) (ρ : Rat) (l : V → Rat) : Prop where
  cost : ∀ i, O i → (size (fun y => sole G P i y ∧ skip y):Rat)*ρ ≤ (size X:Rat)*l i
  exactCost : ∀ i x, O i → X x → 0 < size (leftover G P skip i x) →
    l i < touches G (sole G P i) ρ x ∧
    (size (leftover G P skip i x):Rat)*ρ ≤ touches G (sole G P i) ρ x-l i+ρ

theorem blockAll (G : Graph V) (X : V → Prop) (sub : ∀ i, O i → P i)
    (pρ : 0 ≤ ρ) (low : ∀ i, O i → 0 ≤ l i) :
    ∃ skip, Blocking G P O X skip ρ l := by
  let U := fun i x y => sole G P i y ∧ G.adj x y
  let B := fun i x => choose (reservePart (U i x) ρ (maxBoth 0 (l i)).1)
  have h (i x : V) (oi : O i) :
      (∀ y, B i x y → U i x y) ∧ (size (B i x):Rat)*ρ ≤ l i ∧
        (size (B i x) = size (U i x) ∨ l i < ((size (B i x):Rat)+1)*ρ) := by
    have a := choose_spec (reservePart (U i x) ρ (maxBoth 0 (l i)).1)
    have e : max 0 (l i)=l i := if_pos (low i oi)
    change (∀ y, B i x y → U i x y) ∧ (size (B i x):Rat)*ρ ≤ max 0 (l i) ∧
        (size (B i x) = size (U i x) ∨ max 0 (l i) < ((size (B i x):Rat)+1)*ρ) at a
    rw [e] at a
    exact a
  let skip := fun y => ∃ i x, O i ∧ X x ∧ B i x y
  refine ⟨skip,?_,?_⟩
  · intro i oi
    have use : size (fun y => sole G P i y ∧ skip y) ≤ onS X (fun x => size (B i x)) := by
      apply sizeUnionCost
      rintro y ⟨a,j,x,oj,px,b⟩
      have e := a.2 j (sub j oj) ((h j x oj).1 y b).1.1
      exact ⟨x,px,e ▸ b⟩
    have u : rows X (fun x => (size (B i x):Rat)*ρ) ≤ rows X (fun _ => l i) :=
      qMono fun x _ => (h i x oi).2.1
    rw [qRight,qCast,qConst] at u
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr use) pρ) u
  intro i x oi px big
  obtain ⟨inside,_,more⟩ := h i x oi
  have keep : size (leftover G P skip i x)+size (B i x) ≤ size (U i x) :=
    restAndUsed inside (fun y a => ⟨i,x,oi,px,a⟩)
  have a := Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr keep) pρ
  have hi : size (B i x)+1 ≤ size (U i x) := by omega
  have d := Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr hi) pρ
  rw [Rat.intCast_add] at a
  rw [Rat.intCast_add,Rat.intCast_ofNat] at d
  have t := more.resolve_left (by omega)
  have eq : touches G (sole G P i) ρ x=(size (U i x):Rat)*ρ := by rw [touches,degSize]
  rw [eq]
  grind

theorem Blocking.width (b : Blocking G P O X skip ρ l)
    (pρ : 0 ≤ ρ) {i : V} (oi : O i) (x : V) :
    missed G (sole G P i) ρ x-(size X:Rat)*l i ≤
      (size (offeredList G P skip i x):Rat)*ρ := by
  let U := misses G (sole G P i) x
  have c : ∀ y, I (U y) = I (offeredList G P skip i x y)+I (U y ∧ skip y) := by
    intro y
    change I (U y) = I (U y ∧ ¬skip y)+I (U y ∧ skip y)
    by_cases q : skip y <;> simp [I,q]
  have sub : size (fun y => U y ∧ skip y) ≤ size (fun y => sole G P i y ∧ skip y) :=
    sizeMono fun _ h => ⟨h.1.1,h.2⟩
  have a := Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr sub) pρ
  have p := b.cost i oi
  change (size U:Rat)*ρ-_ ≤ _
  rw [cutSize c,Rat.intCast_add]
  grind

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.blockAll
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Blocking.width
