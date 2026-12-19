/- Derived from PairFlow.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760FlowPair
noncomputable section
open Classical Private617
namespace FixGraph.Front.Inversion
open FixGraph.Front.Replacement
set_option maxHeartbeats 6500000
set_option maxRecDepth 60000

variable {V : Type} [Space V] {G : Graph V}
variable {P L H T S A : V → Prop} {B : V → V → Prop}
variable {m π σ : V → Rat} {f : V → V → Rat}
variable {E y d extra : Rat}

/-- H denotes the labels on which the loss budget is distributed.
T denotes all active origins, including any special rows S. -/
theorem LossMixture.corners {N : V → V → Rat}
    (b : LossMixture H d E m π) (py : 0 < y)
    (orig : ∀ i, T i → ¬S i → H i)
    (nn : ∀ i j, T i → T j → 0 ≤ N i j)
    (test : ∀ k, H k → scaledTerms T S (pairMass d E k) d y N + extra < d) :
    scaledTerms T S m d y N + extra < d := by
  have pd := b.positive
  have h : FixedPool H T S m π m (fun _ => E) (fun _ => E-d) d E := by
    refine ⟨b,orig,?_,?_,?_⟩
    · intro i _ _
      have := b.ord
      grind
    · intro i _ _; grind
    · intro i a u
      exact b.covers i (orig i a u)
  exact h.finish (Rat.le_of_lt pd) py nn test

theorem LossMixture.minimum (b : LossMixture H d E m π)
    {i : V} (hi : H i) : d ≤ m i := by
  have h := b.covers i hi
  have p := atomLoad hi b.nn
  rw [b.prob] at p
  have t := Rat.mul_nonneg (show 0 ≤ E-d by have := b.ord; grind) (show 0 ≤ 1-π i by grind)
  grind

theorem LossMixture.actual
    (b : LossMixture H d E m π) (py : 0 < y)
    (orig : ∀ i, T i → ¬S i → H i)
    (positive : ∀ i x, T i → 0 ≤ f i x)
    (ordinary : ∀ i, T i → ¬S i → m i ≤ σ i)
    (special : ∀ i, T i → S i → y ≤ σ i)
    (hz : d*rows T (fun i => hazard G A (f i)) ≤ extra)
    (test : ∀ k, H k →
      scaledTerms T S (pairMass d E k) d y (flowCost G P B (rawFlow σ f)) + extra < d) :
    conflictScore G P A B T f < 2 := by
  have pd := b.positive
  have sm (i : V) (hi : T i) : 0 < listFloor S m y i ∧ listFloor S m y i ≤ σ i := by
    by_cases si : S i
    · rw [listFloor,if_pos si]
      exact ⟨py,special i hi si⟩
    rw [listFloor,if_neg si]
    have m₁ := b.minimum (orig i hi si)
    exact ⟨by grind,ordinary i hi si⟩
  have rn (i x : V) (hi : T i) : 0 ≤ rawFlow σ f i x := by
    have h := sm i hi
    exact Rat.mul_nonneg (show 0 ≤ σ i by grind) (positive i x hi)
  have nn : ∀ i j, T i → T j → 0 ≤ flowCost G P B (rawFlow σ f) i j :=
    fun _ _ => flowNN rn
  exact passedOffers positive pd sm hz (b.corners py orig nn test)

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.LossMixture.corners
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.LossMixture.actual
