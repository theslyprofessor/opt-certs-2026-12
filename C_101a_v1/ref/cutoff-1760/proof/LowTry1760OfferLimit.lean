/- Derived from OfferLimit.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760Replacement
noncomputable section
open Classical
namespace FixGraph.Front.Replacement
set_option maxHeartbeats 3300000
variable {V : Type} [Space V] {G : Graph V} {r : Int}
variable {P Q A S : V → Prop} {B : V → V → Prop}

/-- There can be arbitrarily many offers in one row. Keep one when
available, and use the pivot itself in a row without any offer. -/
theorem offerLimit (bound : cap G (allV V) r)
    (pivots : Free G (allV V) P) (prescribed : Free G (allV V) A)
    (sub : ∀ i, Q i → P i)
    (avoids : ∀ x y, S x → A y → ¬G.adj x y)
    (pair : ∀ i j x y, Q i → Q j → B i x → B j y → S x → S y → G.adj x y → i=j)
    (fallback : ∀ i, Q i → (¬∃ x, B i x ∧ S x) →
      (∀ x, A x → ¬G.adj i x) ∧ (∀ x, S x → ¬G.adj i x)) :
    size A+size Q ≤ r := by
  let good := fun i x => (B i x ∧ S x) ∨
    (x=i ∧ (∀ y, A y → ¬G.adj i y) ∧ (∀ y, S y → ¬G.adj i y))
  have pick (i : V) : ∃ x, Q i → good i x := by
    by_cases q : Q i
    · by_cases p : ∃ x, B i x ∧ S x
      · obtain ⟨x,h⟩ := p
        exact ⟨x,fun _ => Or.inl h⟩
      · exact ⟨i,fun _ => Or.inr ⟨rfl,fallback i q p⟩⟩
    · exact ⟨i,fun h => (q h).elim⟩
  let f := fun i => Classical.choose (pick i)
  have valid (i : V) (qi : Q i) : good i (f i) := Classical.choose_spec (pick i) qi
  apply addRows bound prescribed.sep f
  · intro i qi x ax
    rcases valid i qi with ⟨_,sx⟩ | ⟨h,u,_⟩
    · exact avoids _ x sx ax
    · rw [h]
      exact u x ax
  · intro i j qi qj adj
    rcases valid i qi with ⟨bi,si⟩ | ⟨hi,_,ui⟩
    · rcases valid j qj with ⟨bj,sj⟩ | ⟨hj,_,uj⟩
      · exact pair i j _ _ qi qj bi bj si sj adj
      · rw [hj] at adj
        exact (uj _ si (G.sym adj)).elim
    · rw [hi] at adj
      rcases valid j qj with ⟨_,sj⟩ | ⟨hj,_,_⟩
      · exact (ui _ sj adj).elim
      · rw [hj] at adj
        exact pivots.sep i j (sub i qi) (sub j qj) adj

end FixGraph.Front.Replacement
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.offerLimit
