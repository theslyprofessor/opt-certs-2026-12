/- Derived from TrimRank.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowNewMass

noncomputable section
open Classical
namespace FixGraph.Front.Inversion
set_option maxHeartbeats 2400000

variable {V : Type} [Space V]

/-- An initial segment with arbitrary tie choices. All omitted elements
witness saturation even when the capacity is zero. -/
structure Trimmed (S T : V → Prop) (rank : V → Int) (k : Int) : Prop where
  sub : ∀ x, T x → S x
  limit : size T ≤ k
  order : ∀ x, S x → ¬T x → size T = k ∧ ∀ y, T y → rank y ≤ rank x

theorem trimRank (S : V → Prop) (rank : V → Int) (k : Int) (hk : 0 ≤ k) :
    ∃ T, Trimmed S T rank k := by
  suffices h : ∀ n : Nat, ∀ A : V → Prop, size A ≤ (n:Int) →
      ∃ T, Trimmed A T rank k from h (size S).toNat S (by omega)
  intro n
  induction n with
  | zero =>
    intro A h
    exact ⟨A,fun _ a => a,by omega,fun _ a b => False.elim (b a)⟩
  | succ n ih =>
    intro A h
    by_cases few : size A ≤ k
    · exact ⟨A,fun _ a => a,few,fun _ a b => False.elim (b a)⟩
    obtain ⟨x,ax,top⟩ := minOn (P:=A) (fun x => -rank x) (someP (by omega))
    let B := fun y => A y ∧ y≠x
    have count : size B + 1 = size A := apartOne A x ax
    obtain ⟨T,t⟩ := ih B (by omega)
    have full : size T = k := by
      by_cases u : ∀ z, B z → T z
      · have z := sizeMono u
        have l := t.limit
        omega
      · have v : ∃ z, B z ∧ ¬T z := by
          apply Classical.byContradiction
          intro c
          exact u (fun z b => Classical.byContradiction fun w => c ⟨z,b,w⟩)
        obtain ⟨z,b,w⟩ := v
        exact (t.order z b w).1
    refine ⟨T,fun y ty => (t.sub y ty).1,t.limit,?_⟩
    intro z az nz
    by_cases e : z=x
    · subst z
      refine ⟨full,?_⟩
      intro y ty
      have := top y (t.sub y ty).1
      omega
    · exact t.order z ⟨az,e⟩ nz

/-- A prefix that fits cannot be cut by the selected initial segment. -/
theorem noShortLoss {S T : V → Prop} {rank : V → Int} {k z : Int}
    (t : Trimmed S T rank k) (fits : size (fun x => S x ∧ rank x ≤ z) ≤ k)
    {x : V} (a : S x) (v : rank x ≤ z) : T x := by
  apply Classical.byContradiction
  intro no
  obtain ⟨full,top⟩ := t.order x a no
  have u : size (fun y => T y ∨ y=x) ≤ size (fun y => S y ∧ rank y ≤ z) := by
    apply sizeMono
    rintro y (w|rfl)
    · exact ⟨t.sub y w,Int.le_trans (top y w) v⟩
    · exact ⟨a,v⟩
  rw [addPoint T x no,full] at u
  omega

end FixGraph.Front.Inversion

set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.trimRank
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.noShortLoss
