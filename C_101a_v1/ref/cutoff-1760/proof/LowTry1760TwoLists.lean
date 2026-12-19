/- Derived from TwoLists.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760PivotEnergy
import LowTry1760SmallLists
import LowNewOwners

noncomputable section
open Classical
namespace FixGraph.Front.Inversion
set_option maxHeartbeats 3200000
variable {V : Type} [Space V]
variable {G : Graph V} {W P E U : V → Prop} {y : V}

theorem joinFree (u : Free G W U) (e : Free G W E)
    (apart : ∀ a b, U a → E b → ¬G.adj a b) :
    Free G W (fun x => U x ∨ E x) ∧ size (fun x => U x ∨ E x) = size U + size E := by
  refine ⟨⟨?_,?_⟩,cutSize (unionCut (fun x p q => apart x x p q (G.refl x)))⟩
  · intro x p
    exact p.elim (u.inside x) (e.inside x)
  · rintro a b (ua|ea) (ub|eb) h
    · exact u.sep a b ua ub h
    · exact False.elim (apart a b ua eb h)
    · exact False.elim (apart b a ub ea (G.sym h))
    · exact e.sep a b ea eb h

def sups (G : Graph V) (P : V → Prop) (y i : V) := P i ∧ G.adj y i
def missed (G : Graph V) (W P : V → Prop) (y i : V) := misses G (home G W P i) y

theorem noSelection (h : Best G W P) (wy : W y)
    (free : Free G (fun x => ∃ i, sups G P y i ∧ missed G W P y i x) E) :
    size E < size (sups G P y) := by
  let S := sups G P y
  let T := fun i => P i ∧ ¬G.adj y i
  have q : size P=size S+size T := by
    apply cutSize
    intro i
    by_cases a : G.adj y i <;> simp [I,S,sups,T,a]
  have ft : Free G W T :=
    ⟨fun i p => h.inside i p.1,fun i j a b => h.sep i j a.1 b.1⟩
  have fy := enlarge ft wy (fun i p => p.2)
  have fe : Free G W E := by
    refine ⟨?_,free.sep⟩
    intro x p
    obtain ⟨_,_,m⟩ := free.inside x p
    exact m.1.1
  have apart : ∀ a b, (T a ∨ a=y) → E b → ¬G.adj a b := by
    intro a b p t
    obtain ⟨i,u,m⟩ := free.inside b t
    rcases p with p|rfl
    · intro g
      have e := m.1.2.2 a p.1 (G.sym g)
      exact p.2 (e.symm ▸ u.2)
    · exact m.2
  obtain ⟨g,sizeG⟩ := joinFree fy fe apart
  have z := h.largest _ g
  rw [addPoint T y (fun p => p.2 (G.refl y))] at sizeG
  change size E < size S
  omega

/-- Two distinct supports whose product is bounded already by crossings
among the missed lists themselves. No signs on private deficits are used. -/
theorem twoLists (h : Best G W P) (m : multi G W P y) :
    let S := sups G P y
    let U := missed G W P y
    ∃ i j, S i ∧ S j ∧ i≠j ∧
      2*size (U i)*size (U j) ≤ clashes G S U ∧
      clashes G S U ≤ clashes G S (home G W P) := by
  intro S U
  have mono' : clashes G S U ≤ clashes G S (home G W P) :=
    clashesMono G (fun _ _ _ p => p.1)
  apply Classical.byContradiction
  intro bad
  have cheap (i j : V) (a : S i) (b : S j) (n : i≠j) :
      clashes G S U < 2*size (U i)*size (U j) := by
    have none : ¬2*size (U i)*size (U j) ≤ clashes G S U :=
      fun t => bad ⟨i,j,a,b,n,t,mono'⟩
    omega
  have full (i : V) (a : S i) : 0 < size (U i) := by
    have big : 2 ≤ size S := by
      have u := m.2
      rw [degSize] at u
      exact u
    have t := apartOne S i a
    obtain ⟨j,b,n⟩ := someP (P:=fun j => S j ∧ j≠i) (by omega)
    have lim := cheap i j a b (Ne.symm n)
    have ok := clashesNN G S U
    have f := sz (U i)
    apply Classical.byContradiction
    intro no
    rw [show size (U i)=0 by omega,Int.mul_zero,Int.zero_mul] at lim
    omega
  obtain ⟨E,t,e⟩ := listSelection G S U full cheap
  have u : size E < size S := noSelection h m.1 t
  omega

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.twoLists
