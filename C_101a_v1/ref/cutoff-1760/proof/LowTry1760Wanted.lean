/- Derived from Wanted.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760Pressure
import LowTry1760OfferLimit

/-! Forced choices after freezing the credits. Exactly r+1 rows and
    prescribed points are required in either branch. -/
noncomputable section
open Classical Private617
namespace FixGraph.Front.Extension
open Inversion Replacement
set_option maxHeartbeats 3400000
set_option maxRecDepth 64000
variable {V : Type} [Space V] {G : Graph V} {P L W X Q : V → Prop}
variable {A H : V → V → Prop} {r prev i : Nat} {u B : Rat} {v : Row} {k : V → Int}
variable {l : V → Rat} {F : V → V → Rat} {ρ σ : Rat} {w : V → Rat}

def configuration (G : Graph V) (P X Q : V → Prop) (C : V → V → Prop)
    (ρ σ : Rat) (w : V → Rat) :=
  (∃ j x, P j ∧ X = (fun z => z=x) ∧ Q=P ∧ deficient G (C j) ρ w x ∧
    σ ≤ missed G (C j) ρ x) ∨
  (∃ j x y, P j ∧ X = (fun z => z=x ∨ z=y) ∧ Q=(fun t => P t ∧ t≠j) ∧
    deficient G (C j) ρ w x ∧ deficient G (C j) ρ w y ∧ ¬ G.adj x y ∧
    missed G (C j) ρ x < σ ∧ missed G (C j) ρ y < σ ∧ w x+w y < σ)

structure Needed (G : Graph V) (P L X Q : V → Prop) (r : Int) : Prop where
  points : Free G (allV V) X
  labels : ∀ i, Q i → P i
  sizeX : size X = 1 ∨ size X = 2
  special : size (specials G L Q X) ≤ size X
  total : size X + size Q = r+1

theorem Pressure.wanted (a : Pressure G P L W A H r prev i B u v k l F)
    (frame : Frame G P (r:Int)) :
    ∃ X Q, Needed G P L X Q (r:Int) ∧
      configuration G P X Q (primary G P L A H) (r:Rat)⁻¹ v.s (collected P F) := by
  rcases a.ledger.demanded with ⟨j,p,x,d,b⟩ | ⟨_,j,p,x,y,h,g,no,c,t,m⟩
  · have n : size (fun z => z=x) = 1 := sing x
    refine ⟨fun z => z=x,P,⟨⟨fun _ _ => trivial,?_⟩,fun _ u => u,Or.inl n,?_,?_⟩,
      Or.inl ⟨j,x,p,rfl,rfl,d,b⟩⟩
    · intro z z' h g _
      exact h.trans g.symm
    · apply countSpecials
      rintro _ rfl
      exact a.single j _ p d.1 b
    · rw [n,frame.order]; omega
  · have ne : y≠x := by rintro rfl; exact no (G.refl _)
    have n : size (fun z => z=x ∨ z=y) = 2 := by
      rw [addPoint (fun z => z=x) y ne,show size (fun z => z=x)=1 from sing x]
      omega
    refine ⟨fun z => z=x ∨ z=y,fun z => P z ∧ z≠j,
      ⟨⟨fun _ _ => trivial,?_⟩,fun _ u => u.1,Or.inr n,?_,?_⟩,
      Or.inr ⟨j,x,y,p,rfl,rfl,h,g,no,c,t,m⟩⟩
    · rintro _ _ (rfl|rfl) (rfl|rfl) e
      · rfl
      · exact (no e).elim
      · exact (no (G.sym e)).elim
      · rfl
    · apply countSpecials
      rintro z (rfl|rfl)
      · exact a.pair j _ p h.1
      · exact a.pair j _ p g.1
    · have q := apartOne P j p
      rw [n]; have o := frame.order; omega

theorem Needed.crash {C : V → V → Prop} {S : V → Prop}
    (need : Needed G P L X Q r) (frame : Frame G P (r:Int))
    (bound : cap G (allV V) (r:Int))
    (avoids : ∀ x y, S x → X y → ¬G.adj x y)
    (pair : ∀ i j x y, Q i → Q j → C i x → C j y → S x → S y → G.adj x y → i=j)
    (fallback : ∀ i, Q i → (¬∃ x, C i x ∧ S x) →
      (∀ x, X x → ¬G.adj i x) ∧ (∀ x, S x → ¬G.adj i x)) : False := by
  have h := offerLimit bound frame.free need.points need.labels avoids pair fallback
  have t := need.total
  omega

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Pressure.wanted
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Needed.crash
