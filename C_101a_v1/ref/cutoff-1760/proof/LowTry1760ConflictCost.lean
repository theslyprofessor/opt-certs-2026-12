/- Derived from ConflictCost.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760Replacement

noncomputable section
open Classical
namespace FixGraph.Front.Replacement
set_option maxHeartbeats 3200000
set_option maxRecDepth 60000

variable {V : Type} [Space V]

private def first (x y : V) : List V → Prop
  | [] => False
  | z::zs => z = x ∨ (z ≠ y ∧ first x y zs)

omit [Space V] in
private theorem first_unique {x y : V} (ne : x≠y) (l : List V) (hx : x ∈ l) (hy : y ∈ l) :
    (first x y l ∧ ¬first y x l) ∨ (first y x l ∧ ¬first x y l) := by
  induction l with
  | nil => simp at hx
  | cons z l ih =>
    by_cases zx : z=x
    · subst z
      simp [first,ne]
    by_cases zy : z=y
    · subst z
      simp [first,Ne.symm ne]
    have x' : x ∈ l := (List.mem_cons.mp hx).resolve_left (Ne.symm zx)
    have y' : y ∈ l := (List.mem_cons.mp hy).resolve_left (Ne.symm zy)
    simpa [first,zx,zy] using ih x' y'

/-- A fresh edge is always an unordered nonedge of the original layer. -/
def fresh (G : Graph V) (L : V → Prop) (t : V → V) (x y : V) :=
  ¬G.adj x y ∧ (Hit G L t x y ∨ Hit G L t y x)

/-- Orient fresh edges by the common enumeration, for charging exactly once. -/
def mark (G : Graph V) (L : V → Prop) (t : V → V) (x y : V) :=
  fresh G L t x y ∧ first x y Space.points

variable (G : Graph V) (L W : V → Prop) (t : V → V)

omit [Space V] in
theorem fresh_swap {x y : V} (p : fresh G L t x y) : fresh G L t y x :=
  ⟨fun a => p.1 (G.sym a),p.2.symm⟩

theorem mark_iff (x y : V) :
    (mark G L t x y ∨ mark G L t y x) ↔ fresh G L t x y := by
  constructor
  · rintro (p|p)
    · exact p.1
    · exact fresh_swap G L t p.1
  · intro p
    have ne : x≠y := by intro h;subst y;exact p.1 (G.refl x)
    rcases first_unique ne Space.points (Space.complete x) (Space.complete y) with h|h
    · exact Or.inl ⟨p,h.1⟩
    · exact Or.inr ⟨fresh_swap G L t p,h.1⟩

theorem mark_covers : Covers G L W t (mark G L t) := by
  intro x y _ _ no h
  exact (mark_iff G L t x y).mpr ⟨no,Or.inl h⟩

theorem mark_indicator (x y : V) :
    I (fresh G L t x y) = I (mark G L t x y) + I (mark G L t y x) := by
  by_cases p : fresh G L t x y
  · have ne : x≠y := by intro h;subst y;exact p.1 (G.refl x)
    rcases first_unique ne Space.points (Space.complete x) (Space.complete y) with h|h
    · rw [pos p,pos (show mark G L t x y from ⟨p,h.1⟩),
          neg (show ¬mark G L t y x from fun v => h.2 v.2),Int.add_zero]
    · rw [pos p,neg (show ¬mark G L t x y from fun v => h.2 v.2),
          pos (show mark G L t y x from ⟨fresh_swap G L t p,h.1⟩),Int.zero_add]
  · rw [neg p,neg (show ¬mark G L t x y from fun v => p v.1),
        neg (show ¬mark G L t y x from fun v => p (fresh_swap G L t v.1)),Int.zero_add]

theorem cost_exact :
    2 * cost (mark G L t) W =
      onS W (fun x => onS W (fun y => I (fresh G L t x y))) := by
  let f := fun x y => I (mark G L t x y)
  have step : onS W (fun x => onS W (fun y => I (fresh G L t x y))) =
      onS W (fun x => onS W (fun y => f x y + f y x)) := by
    apply onEq
    intro x _
    apply onEq
    intro y _
    exact mark_indicator G L t x y
  rw [step]
  simp only [onAdd]
  change 2 * onS W (fun x => onS W (f x)) =
    onS W (fun x => onS W (f x)) + onS W (fun y => onS W (fun x => f x y))
  rw [← onSwap W W f]
  omega

theorem mark_volume :
    vol (augmented G (mark G L t)) W = vol G W + 2 * cost (mark G L t) W := by
  rw [cost_exact]
  unfold vol deg
  rw [← onAdd]
  apply onEq
  intro x _
  rw [← onAdd]
  apply onEq
  intro y _
  change I (G.adj x y ∨ mark G L t x y ∨ mark G L t y x) =
    I (G.adj x y) + I (fresh G L t x y)
  rw [mark_iff]
  by_cases h : G.adj x y
  · rw [pos (show G.adj x y ∨ fresh G L t x y from Or.inl h),pos h,
        neg (show ¬fresh G L t x y from fun p => p.1 h),Int.add_zero]
  · rw [neg h,Int.zero_add]
    simp only [h,false_or]

/-- Separated causes in the load budget. -/
def against (G : Graph V) (L : V → Prop) (t : V → V) (x y : V) : Prop :=
  (∃ i, L i ∧ G.adj x i) ∧ G.adj (t x) y

def across (G : Graph V) (L : V → Prop) (t : V → V) (x y : V) : Prop :=
  ∃ i j, L i ∧ G.adj x i ∧ L j ∧ G.adj y j ∧ i ≠ j ∧ G.adj (t x) (t y)

omit [Space V] in
theorem causes (x y : V) :
    I (fresh G L t x y) ≤
      I (against G L t x y) + I (against G L t y x) + I (across G L t x y) := by
  have n₁ := nn (against G L t x y)
  have n₂ := nn (against G L t y x)
  have n₃ := nn (across G L t x y)
  by_cases h : fresh G L t x y
  · rw [pos h]
    rcases h.2 with ⟨i,li,a,p|⟨j,lj,b,ne,e⟩⟩ | ⟨j,lj,b,p|⟨i,li,a,ne,e⟩⟩
    · have := pos (show against G L t x y from ⟨⟨i,li,a⟩,p⟩)
      omega
    · have := pos (show across G L t x y from ⟨i,j,li,a,lj,b,ne,e⟩)
      omega
    · have := pos (show against G L t y x from ⟨⟨j,lj,b⟩,p⟩)
      omega
    · have := pos (show across G L t x y from ⟨i,j,li,a,lj,b,Ne.symm ne,G.sym e⟩)
      omega
  · rw [neg h]
    omega

theorem cost_causes :
    2 * cost (mark G L t) W ≤
      2 * cost (against G L t) W + cost (across G L t) W := by
  rw [cost_exact]
  let f := fun x y => I (against G L t x y)
  let g := fun x y => I (across G L t x y)
  have h : onS W (fun x => onS W (fun y => I (fresh G L t x y))) ≤
      onS W (fun x => onS W (fun y => f x y + f y x + g x y)) := by
    apply onMono
    intro x _
    apply onMono
    intro y _
    exact causes G L t x y
  apply Int.le_trans h
  simp only [onAdd]
  change onS W (fun x => onS W (f x)) + onS W (fun y => onS W (fun x => f x y))
      + onS W (fun x => onS W (g x)) ≤
    2 * onS W (fun x => onS W (f x)) + onS W (fun x => onS W (g x))
  rw [← onSwap W W f]
  omega

end FixGraph.Front.Replacement

set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.mark_covers
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.cost_exact
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.mark_volume
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.cost_causes
