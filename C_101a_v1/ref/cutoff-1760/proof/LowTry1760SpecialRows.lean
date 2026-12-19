/- Derived from SpecialRows.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760StrongConstruct
import LowTry1760Primary
import LowTry1760Prescribed

/-! Required light labels can intersect a prescribed set only through
    supports. There are at most as many such labels as prescribed points. -/
noncomputable section
open Classical FixGraph.Front.Inversion FixGraph.Front.Replacement
namespace FixGraph.Front.Extension
set_option maxHeartbeats 3200000
variable {V : Type} [Space V]
variable {G : Graph V} {P L W R X : V → Prop} {A H : V → V → Prop}
variable {k : V → Int} {w z ρ b σ : Rat} {r : Int} {i x : V}

def supportAt (G : Graph V) (L R : V → Prop) (x i : V) :=
  L i ∧ R i ∧ G.adj x i

def specials (G : Graph V) (L R X : V → Prop) (i : V) :=
  L i ∧ R i ∧ ∃ x, X x ∧ G.adj x i

theorem countSpecials (h : ∀ x, X x → size (supportAt G L R x) ≤ 1) :
    size (specials G L R X) ≤ size X := by
  have hi := onMono (P:=X) (f:=fun x => size (supportAt G L R x)) (g:=fun _ => 1) h
  rw [onConst,Int.mul_one] at hi
  apply Int.le_trans _ hi
  unfold size
  rw [onSum]
  apply mono
  intro j
  rw [onI]
  by_cases p : specials G L R X j
  · rw [pos p]
    obtain ⟨a,b,x,px,e⟩ := p
    rw [←sing x]
    apply sizeMono (P:=fun y => y=x)
    rintro y rfl
    exact ⟨px,a,b,e⟩
  rw [neg p]
  exact sz _

/-- A point of any light row has that row as a support. When its row
    is omitted at most one support remains, even for a light-light double. -/
theorem pairSupport (frame : Frame G P r) (t : Removed G P L W A k w z)
    (s : IsSplit W (heavyLabels P L) H)
    (pi : P i) (px : primary G P L A H i x) :
    size (supportAt G L (fun j => P j ∧ j≠i) x) ≤ 1 := by
  apply szLeOne
  intro j l hj hl
  by_cases a : L i
  · rw [primary,if_pos a] at px
    have ei : G.adj x i := px.elim (fun u => u.1) (fun u => (t.assigned i x a u).2.1)
    by_cases h : j=l
    · exact h
    rcases (twoNeighbours frame hj.2.1.1 hl.2.1.1 h hj.2.2 hl.2.2).2.2 i pi ei with d|d
    · exact False.elim (hj.2.1.2 d.symm)
    · exact False.elim (hl.2.1.2 d.symm)
  rw [primary,if_neg a] at px
  exact oneFromHeavy frame t.sub t.heavy x j l (s.inside ⟨pi,a⟩ px) hj.1 hl.1 hj.2.2 hl.2.2

theorem lightMissing (t : Removed G P L W A k w z) (li : L i)
    (pρ : 0 ≤ ρ) (limit : (size (A i):Rat)*ρ ≤ b) :
    missed G (lightPart G P A i) ρ x ≤ (width G P i x : Rat)*ρ + b := by
  have a : ∀ y, I (lightPart G P A i y) = I (sole G P i y) + I (A i y) :=
    unionCut (fun y p q => notSole (t.assigned i y li q).1 i p)
  have h := Rat.mul_le_mul_of_nonneg_right
    (Rat.intCast_le_intCast.mpr (show size (misses G (A i) x) ≤ size (A i) from
      sizeMono fun _ h => h.1)) pρ
  rw [missed,missCut a,Rat.intCast_add,width]
  grind

/-- A large singleton in an enlarged light row must be an assigned
    double with no other light support. The width parameters are in
    raw counts, ρ is mass per vertex and b bounds assigned mass. -/
theorem assignedSingle (frame : Frame G P r) (t : StrongRemoved G P L W A k w z)
    (li : L i) (px : lightPart G P A i x)
    (pρ : 0 ≤ ρ) (pw : 0 ≤ w) (limit : (size (A i):Rat)*ρ ≤ b)
    (guard : w*ρ+b < σ) (hi : σ ≤ missed G (lightPart G P A i) ρ x) :
    A i x ∧ (∀ j, L j → G.adj x j → j=i) ∧
    missed G (lightPart G P A i) ρ x - b ≤ (width G P i x:Rat)*ρ ∧
    missed G (lightPart G P A i) ρ x ≤ z*ρ+b := by
  have m := lightMissing (x:=x) t.toRemoved li pρ limit
  have far : w < (width G P i x : Rat) := by
    apply Classical.byContradiction
    intro no
    have := Rat.mul_le_mul_of_nonneg_right (show (width G P i x : Rat) ≤ w by grind) pρ
    grind
  have ax : A i x := by
    rcases px with a|a
    · have no (y : V) : ¬ misses G (sole G P i) x y :=
        fun p => p.2 (frame.rows i (t.sub i li) x y a p.1)
      have empty : width G P i x = 0 := by
        unfold width size
        rw [FixGraph.eq (fun y => neg (no y)),const,Int.mul_zero]
      rw [empty,Rat.intCast_ofNat] at far
      grind
    exact a
  have ea := t.assigned i x li ax
  have cap := Rat.mul_le_mul_of_nonneg_right ea.2.2 pρ
  refine ⟨ax,?_,by grind,by grind⟩
  intro j lj e
  apply Classical.byContradiction
  intro ne
  have := t.shortBoth i x li ax ⟨j,i,lj,li,ne,e,ea.2.1⟩
  grind

theorem singleSupport (frame : Frame G P r) (t : StrongRemoved G P L W A k w z)
    (s : IsSplit W (heavyLabels P L) H)
    (pi : P i) (px : primary G P L A H i x)
    (pρ : 0 ≤ ρ) (pw : 0 ≤ w) (limit : ∀ j, L j → (size (A j):Rat)*ρ ≤ b)
    (guard : w*ρ+b < σ) (hi : σ ≤ missed G (primary G P L A H i) ρ x) :
    size (supportAt G L P x) ≤ 1 := by
  apply szLeOne
  intro j l hj hl
  by_cases a : L i
  · rw [primary,if_pos a] at px hi
    have only := (assignedSingle frame t a px pρ pw (limit i a) guard hi).2.1
    exact (only j hj.1 hj.2.2).trans (only l hl.1 hl.2.2).symm
  rw [primary,if_neg a] at px
  exact oneFromHeavy frame t.sub t.heavy x j l (s.inside ⟨pi,a⟩ px) hj.1 hl.1 hj.2.2 hl.2.2

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.singleSupport
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.pairSupport
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.countSpecials
