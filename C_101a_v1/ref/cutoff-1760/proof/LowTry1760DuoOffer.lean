/- Derived from DuoOffer.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760OfferSample
import LowTry1760MixedBlocks
noncomputable section
open Classical
namespace FixGraph.Front.Replacement
open FixGraph.Front.Inversion
set_option maxHeartbeats 4600000
set_option maxRecDepth 60000

variable {V Y : Type} [Space V] [Space Y] {G : Graph V}
variable {P L H W A Q T : V → Prop} {B : V → V → Prop}
variable {p : V → Y → Rat} {r : Int}
variable {head tail : V → Y → V}

def duoOffer (head tail : V → Y → V) (k : V) (b : Y) (x : V) :=
  x=head k b ∨ x=tail k b

/-- One direct representative per active origin, and at most one extra
representative in a light clique. Repeating the first point denotes
an option which supplies no replacement. -/
structure Duo (G : Graph V) (P L Q A T : V → Prop) (B : V → V → Prop)
    (head tail : V → Y → V) (p : V → Y → Rat) : Prop where
  sub : ∀ i, Q i → P i
  idle : ∀ i, Q i → ¬T i → L i ∧ ∀ y, A y → ¬G.adj i y
  own : ∀ i b, T i → 0 < p i b → mixedBlocks G P L B i (head i b)
  auxiliary : ∀ i b, T i → 0 < p i b → tail i b ≠ head i b →
    ¬G.adj (tail i b) (head i b) ∧ ∃ j, sole G P j (tail i b)
  covers : ∀ i k b, Q i → ¬T i → T k → 0 < p k b → G.adj i (head k b) →
    sole G P i (tail k b)

omit [Space V] [Space Y] in
theorem Duo.cover (d : Duo G P L Q A T B head tail p) :
    supply G Q A (mixedBlocks G P L B) T (duoOffer head tail) p := by
  intro i qi
  by_cases ti : T i
  · exact Or.inl ⟨i,ti,fun b hb => ⟨head i b,d.own i b ti hb,Or.inl rfl⟩⟩
  obtain ⟨li,avoid⟩ := d.idle i qi ti
  refine Or.inr ⟨avoid,?_⟩
  intro k b y tk hb oy adj
  have owned (h : G.adj i (head k b)) : mixedBlocks G P L B i (tail k b) := by
    rw [mixedBlocks,if_pos li]
    exact d.covers i k b qi ti tk hb h
  refine ⟨tail k b,?_,Or.inr rfl⟩
  rcases oy with h|h
  · rw [h] at adj
    exact owned adj
  · rw [h] at adj
    by_cases e : tail k b=head k b
    · rw [e] at adj
      exact owned adj
    · obtain ⟨_,j,s⟩ := d.auxiliary k b tk hb e
      have ji := s.2 i (d.sub i qi) (G.sym adj)
      rw [mixedBlocks,if_pos li,ji]
      exact s

omit [Space Y] in
theorem Duo.within (d : Duo G P L Q A T B head tail p)
    (heavy : HasHeavy G P L W) (joint : ∀ i, I (P i)=I (H i)+I (L i))
    (split : IsSplit W H B) :
    sameOrigin G Q (mixedBlocks G P L B) T (duoOffer head tail) p := by
  intro k b i j x y tk hb qi qj bx by' ox oy adj
  have eqn : x=y := by
    by_cases e : tail k b=head k b
    · unfold duoOffer at ox oy
      rw [e] at ox oy
      exact (ox.elim id id).trans (oy.elim id id).symm
    have n := (d.auxiliary k b tk hb e).1
    rcases ox with rfl|rfl <;> rcases oy with rfl|rfl
    · rfl
    · exact (n (G.sym adj)).elim
    · exact (n adj).elim
    · rfl
  subst y
  exact mixedDisjoint heavy joint split i j x (d.sub i qi) (d.sub j qj) bx by'

/-- Accounting threshold for the entire prescribed set. An upper bound
strictly below two produces all required representatives at once. -/
theorem Duo.limit (d : Duo G P L Q A T B head tail p)
    (defaultOption : Y) (bound : cap G (allV V) r)
    (pivots : Free G (allV V) P) (prescribed : Free G (allV V) A)
    (heavy : HasHeavy G P L W) (joint : ∀ i, I (P i)=I (H i)+I (L i))
    (split : IsSplit W H B) (law : ∀ i, T i → BundleLaw (p i))
    (cheap : conflictScore G P A (mixedBlocks G P L B) T
      (offerMean (duoOffer head tail) p) < 2) :
    size A+size Q ≤ r :=
  sampleOffers defaultOption bound pivots prescribed d.sub law
    (d.within heavy joint split) d.cover cheap

end FixGraph.Front.Replacement
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.Duo.limit
