/- Derived from HeavyPool.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760LossSheet
import LowTry1760HeavyCredit

noncomputable section
open Classical
namespace FixGraph.Front.Extension
open Inversion Replacement
set_option maxHeartbeats 3400000

variable {V : Type} [Space V] {G : Graph V} {P T W : V → Prop} {H : V → V → Prop}
variable {r : Int} {ρ U d σ e : Rat}

theorem poolOfSplit (frame : Frame G P r) (split : IsSplit W T H)
    (nnρ : 0 ≤ ρ) (unit : (r:Rat)*ρ=1)
    (price : (debtIn G T H:Rat)*ρ*ρ/2 ≤ U)
    (eq : (size W:Rat)*ρ-(size T:Rat)=d) :
    Pool T (drift H ρ) (unpaid G H ρ) (surplus G H ρ) ρ U d := by
  refine ⟨?_,?_,fun _ _ => rfl,?_,?_⟩
  · intro i _
    have t : 0 ≤ debt G (H i) := by
      rw [debtSum]
      exact nonneg fun _ => Int.mul_nonneg (nn _) (sz _)
    have l := Rat.mul_nonneg (Rat.intCast_nonneg.mpr t) (Rat.mul_nonneg nnρ nnρ)
    unfold unpaid
    grind
  · intro i _
    have x := slackNN frame nnρ unit (H i)
    unfold slack2 at x
    unfold surplus unpaid drift
    grind
  · rw [unpaidSum]
    exact price
  · rw [driftSum split,eq]

theorem stableMiss (opt : LeastDebt G W T H) (nnρ : 0 ≤ ρ)
    {i j x : V} (ti : T i) (tj : T j) (p : H i x) :
    missed G (H i) ρ x ≤ missed G (H j) ρ x :=
  Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr (opt.stable ti tj p)) nnρ

/-- For a singleton of total credit ≤ t and t at least σ. -/
theorem heavySingle {i x : V} {γ t : Rat} {f : V → Rat}
    (eq : γ=drift H ρ i+surplus G H ρ i/(2*σ-e)+e/2)
    (a : Earned G (H i) (H i) ρ (σ+γ) σ (2*(γ-drift H ρ i)-ρ) (σ-e/2) f)
    (out : ¬ H i x) (s : σ ≤ t) (b : f x ≤ t) :
    1-t-e/2-surplus G H ρ i/(2*σ-e) ≤ missed G (H i) ρ x := by
  have u := touchEq G (H i) ρ x
  have p : touches G (H i) ρ x ≤ t+γ := by
    by_cases l : σ+γ ≤ touches G (H i) ρ x
    · have v := (a.floor (v:=x) ⟨out,l⟩).2
      grind
    grind
  unfold drift at eq
  grind

theorem missBoth (G : Graph V) (B : V → Prop) (nnρ : 0 ≤ ρ) (x y : V) :
    missed G B ρ x + missed G B ρ y - (size B:Rat)*ρ ≤
      (size (fun v => misses G B x v ∧ misses G B y v):Rat)*ρ := by
  have u : size (misses G B x) + size (misses G B y) ≤
      size B + size (fun v => misses G B x v ∧ misses G B y v) := by
    unfold size
    rw [←add,←add]
    apply mono
    intro v
    by_cases hx : misses G B x v <;> by_cases hy : misses G B y v <;>
      simp [I,hx,hy] <;> grind [misses]
  have e := Rat.intCast_le_intCast.mpr u
  simp only [Rat.intCast_add] at e
  have t := Rat.mul_le_mul_of_nonneg_right e nnρ
  unfold missed
  grind

/-- Before service the common list for a pair loses at most one erode. -/
theorem heavyPair {i x y : V} {γ : Rat} {f : V → Rat}
    (nnρ : 0 ≤ ρ) (eq : γ=drift H ρ i+surplus G H ρ i/(2*σ-e)+e/2)
    (a : Earned G (H i) (H i) ρ (σ+γ) σ (2*(γ-drift H ρ i)-ρ) (σ-e/2) f)
    (outX : ¬ H i x) (outY : ¬ H i y) (sx : f x ≤ σ) (sy : f y ≤ σ) :
    1-2*σ-e-erode (drift H ρ) (surplus G H ρ) (2*σ-e) i ≤
      (size (fun v => misses G (H i) x v ∧ misses G (H i) y v):Rat)*ρ := by
  have m := missBoth G (H i) nnρ x y
  have u := heavySingle eq a outX Rat.le_refl sx
  have v := heavySingle eq a outY Rat.le_refl sy
  unfold erode drift
  grind

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.poolOfSplit
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.heavyPair
