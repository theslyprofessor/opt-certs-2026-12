/- Derived from Fallback.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760Prescribed

/-! Global fallback for any partition in the IsSplit convention. -/
noncomputable section
open Classical FixGraph.Front.Inversion FixGraph.Front.Replacement
namespace FixGraph.Front.Extension
set_option maxHeartbeats 2600000
variable {V J : Type} [Space V] [Space J]
variable {G : Graph V} {W : V → Prop} {P : J → Prop} {B : J → V → Prop}
variable {F : V → Rat} {ρ σ : Rat}

/-- IsSplit is stated for integer functions. The same equality follows
    for any rational function, with no choice of a common denominator. -/
theorem splitRows (h : IsSplit W P B) (f : V → Rat) :
    rows W f = rows P (fun i => rows (B i) f) := by
  have t (x : V) : rows P (fun i => (I (B i x):Rat)*f x) = (I (W x):Rat)*f x := by
    rw [qRight,qCast,onI,h.multiplicity]
  rw [qRestrict (S:=W) (L:=allV V) (fun _ _ => trivial)]
  rw [qEq (L:=allV V) (fun x _ => (t x).symm),turnRows]
  exact qEq fun i _ => (qRestrict (S:=B i) (L:=allV V) (fun _ _ => trivial) f).symm

/-- First ask for one point of sufficiently large own-row miss.
    Only if that fails everywhere do we ever ask for a pair.
    Empty rows and zero missed mass are allowed. -/
def demanded (G : Graph V) (P : J → Prop) (B : J → V → Prop)
    (ρ σ : Rat) (F : V → Rat) : Prop :=
  (∃ i, P i ∧ onePoint G (B i) ρ σ F) ∨
  (∀ i, P i → ¬ onePoint G (B i) ρ σ F) ∧ ∃ i, P i ∧ twoPoints G (B i) ρ σ F

theorem fallback (h : IsSplit W P B) (pρ : 0 ≤ ρ) (pσ : 0 < σ)
    (nonneg : ∀ x, W x → 0 ≤ F x)
    (excess : 2*rows W F < ρ*(debtIn G P B:Rat)) :
    demanded G P B ρ σ F := by
  by_cases s : ∃ i, P i ∧ onePoint G (B i) ρ σ F
  · exact Or.inl s
  have no (i : J) (pi : P i) : ¬ onePoint G (B i) ρ σ F := fun a => s ⟨i,pi,a⟩
  refine Or.inr ⟨no,?_⟩
  apply Classical.byContradiction
  intro u
  have d (i : J) (pi : P i) : ρ*(debt G (B i):Rat) ≤ 2*rows (B i) F :=
    rowFallback pρ pσ (fun x px => nonneg x (h.inside pi px)) (no i pi)
      (fun a => u ⟨i,pi,a⟩)
  have a := qMono d
  rw [qMul,qCast,qMul,←splitRows h] at a
  unfold debtIn at excess
  grind

/-- W₀ is ρ² times the unordered nonedge count. The positive
    spare (1-ρ)ρ in the arrival budget gives the strict inequality. -/
theorem fromArrivals (h : IsSplit W P B) (pρ : 0 < ρ) (uρ : ρ < 1) (pσ : 0 < σ)
    (nonneg : ∀ x, W x → 0 ≤ F x)
    (budget : (1-ρ)*ρ + ρ*rows W F ≤ (debtIn G P B:Rat)*ρ*ρ/2) :
    demanded G P B ρ σ F := by
  refine fallback h (Rat.le_of_lt pρ) pσ nonneg ?_
  have pos := Rat.mul_pos (show 0 < 1-ρ by grind) pρ
  apply Classical.byContradiction
  intro no
  have h := Rat.mul_le_mul_of_nonneg_left
    (show ρ*(debtIn G P B:Rat) ≤ 2*rows W F by grind) (Rat.le_of_lt pρ)
  grind

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.fromArrivals
