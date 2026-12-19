import Support

noncomputable section
open Classical
namespace FixGraph.Front.Replacement
set_option maxHeartbeats 3200000
set_option maxRecDepth 60000

variable {A B : Type} [Space A] [Space B]

def occupancy (S : A → Prop) (f : A → B) (z : B) :=
  size (fun x => S x ∧ f x=z)

/-- Occupancy summed over a list counts exactly the assigned demands
landing in the list. -/
theorem recount (S : A → Prop) (f : A → B) (T : B → Prop) :
    onS T (occupancy S f) = size (fun x => S x ∧ T (f x)) := by
  have e : onS T (occupancy S f) =
      onS T (fun z => onS S (fun x => I (z=f x))) := by
    apply onEq
    intro z _
    rw [occupancy,onI]
    apply szEq
    intro x
    exact ⟨fun h => ⟨h.1,h.2.symm⟩,fun h => ⟨h.1,h.2.symm⟩⟩
  rw [e,onSwap,←onI]
  apply onEq
  intro x _
  have q : onS T (fun z => I (z=f x)) = onS (fun z => z=f x) (fun z => I (T z)) :=
    eq (fun z => Int.mul_comm _ _)
  rw [q,onOne]

/-- Count earlier demands that could occupy one of the current columns.
The current demand itself always counts, even if its list is empty. -/
def earlier (S : A → Prop) (allow : A → B → Prop) (rank : A → Int) (d x : A) :=
  S x ∧ rank x ≤ rank d ∧ (x=d ∨ ∃ z, allow x z ∧ allow d z)

private theorem freshColumn {S T : A → Prop} {allow : A → B → Prop}
    {rank : A → Int} {m : B → Int} {d : A} {f : A → B}
    (active : S d) (subT : ∀ x, T x → S x) (outsideT : ¬T d)
    (prev : ∀ x, T x → rank x ≤ rank d)
    (ok : ∀ x, T x → allow x (f x))
    (funds : size (earlier S allow rank d) ≤ onS (allow d) m) :
    ∃ z, allow d z ∧ occupancy T f z < m z := by
  apply Classical.byContradiction
  intro bad
  have full : onS (allow d) m ≤ onS (allow d) (occupancy T f) := by
    apply onMono
    intro z a
    exact Int.le_of_not_gt (fun h => bad ⟨z,a,h⟩)
  rw [recount] at full
  have earlierCount :
      size (fun x => (T x ∧ allow d (f x)) ∨ x=d) ≤ size (earlier S allow rank d) := by
    apply sizeMono
    rintro x (p|rfl)
    · exact ⟨subT x p.1,prev x p.1,Or.inr ⟨f x,ok x p.1,p.2⟩⟩
    · exact ⟨active,Int.le_refl _,Or.inl rfl⟩
  rw [addPoint (fun x => T x ∧ allow d (f x)) d (fun h => outsideT h.1)] at earlierCount
  omega

/-- Serve all demands with integer capacities. Inserting the largest rank
last gives the sorted greedy algorithm. Ties are unrestricted. -/
theorem greedyService (S : A → Prop) (allow : A → B → Prop)
    (rank : A → Int) (m : B → Int) (fallback : A → B)
    (non : ∀ z, 0 ≤ m z)
    (funds : ∀ d, S d → size (earlier S allow rank d) ≤ onS (allow d) m) :
    ∃ f : A → B, (∀ x, S x → allow x (f x)) ∧ ∀ z, occupancy S f z ≤ m z := by
  suffices aux : ∀ n : Nat, ∀ T : A → Prop, (∀ x, T x → S x) → size T ≤ (n:Int) →
      ∃ f : A → B, (∀ x, T x → allow x (f x)) ∧ ∀ z, occupancy T f z ≤ m z from
    aux (size S).toNat S (fun _ h => h) (by omega)
  intro n
  induction n with
  | zero =>
    intro T _ h
    have no (x : A) : ¬T x := by
      intro p
      have l := single (fun a => nn (T a)) x
      rw [pos p] at l
      change 1 ≤ size T at l
      omega
    refine ⟨fallback,fun x p => False.elim (no x p),?_⟩
    intro z
    have v : occupancy T fallback z ≤ size T := by
      apply sizeMono
      exact fun _ p => p.1
    exact Int.le_trans v (Int.le_trans h (non z))
  | succ n ih =>
    intro T subT h
    by_cases small : size T ≤ (n:Int)
    · exact ih T subT small
    obtain ⟨d,td,high⟩ := minOn (P:=T) (fun x => -rank x) (someP (by omega))
    let R := fun x => T x ∧ x≠d
    have count : size T = size R + 1 := by
      have t : size T = size (fun x => R x ∨ x=d) := by
        apply szEq
        intro x
        by_cases j : x=d
        · subst x
          simp [td]
        · simp [R,j]
      exact t.trans (addPoint R d (fun p => p.2 rfl))
    have subR : ∀ x, R x → S x := fun x p => subT x p.1
    obtain ⟨f,ok,paid⟩ := ih R subR (by omega)
    have prev : ∀ x, R x → rank x ≤ rank d := by
      intro x p
      have k := high x p.1
      omega
    obtain ⟨v,good,room⟩ := freshColumn (subT d td) subR (fun p => p.2 rfl)
      prev ok (funds d (subT d td))
    let g := fun x => if x=d then v else f x
    refine ⟨g,?_,?_⟩
    · intro x tx
      by_cases e : x=d
      · subst x
        simpa [g] using good
      · simpa [g,e] using ok x ⟨tx,e⟩
    · intro z
      by_cases e : z=v
      · subst z
        have inc : occupancy T g v ≤ size (fun x => (R x ∧ f x=v) ∨ x=d) := by
          apply sizeMono
          intro x p
          by_cases j : x=d
          · exact Or.inr j
          · exact Or.inl ⟨⟨p.1,j⟩,by simpa [g,j] using p.2⟩
        rw [addPoint (fun x => R x ∧ f x=v) d (fun k => k.1.2 rfl)] at inc
        change occupancy T g v ≤ occupancy R f v + 1 at inc
        omega
      · refine Int.le_trans ?_ (paid z)
        apply sizeMono
        intro x p
        have j : x≠d := by
          intro q
          subst x
          exact e (by simpa [g] using p.2.symm)
        exact ⟨⟨p.1,j⟩,by simpa [g,j] using p.2⟩

end FixGraph.Front.Replacement

set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.recount
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.greedyService
