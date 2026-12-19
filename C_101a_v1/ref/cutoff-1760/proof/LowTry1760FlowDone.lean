/- Derived from FlowDone.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760FlowActual
import LowTry1760OfferCharge
noncomputable section
open Classical Private617
namespace FixGraph.Front.Inversion
open FixGraph.Front.Replacement
set_option maxHeartbeats 5800000
set_option maxRecDepth 60000

variable {J V : Type} [Space J] [Space V]
variable {G : Graph V} {P A : V → Prop} {B : V → V → Prop}
variable {S T : J → Prop} {m σ : J → Rat} {f : J → V → Rat}
variable {d y extra : Rat}

def offeredPairs (G : Graph V) (P : V → Prop) (B : V → V → Prop)
    (T : J → Prop) (f : J → V → Rat) :=
  rows T (fun i => rows T (fun j => if i=j then 0 else flowCost G P B f i j))

def scaledTerms (T S : J → Prop) (m : J → Rat) (d y : Rat) (N : J → J → Rat) :=
  tollAt T N (ordinaryAt S d m)+(1/y)*tollAt T N (specialAt S d m)
    +(d/sq y)*tollAt T N (pairAt S)

theorem expandTerms (T S : J → Prop) (m : J → Rat) (d y : Rat) (N : J → J → Rat) :
    2*scaledTerms T S m d y N =
      rows T (fun i => rows T (fun j => jointAt S m d y i j*N i j)) := by
  let q := fun c : J → J → Rat => rows T (fun i => rows T (fun j => c i j*N i j))
  have split : rows T (fun i => rows T (fun j => jointAt S m d y i j*N i j)) =
      q (ordinaryAt S d m)+(1/y)*q (specialAt S d m)+(d/sq y)*q (pairAt S) := by
    unfold q
    rw [←qMul,←qMul,←qAdd,←qAdd]
    apply qEq
    intro i _
    rw [←qMul,←qMul,←qAdd,←qAdd]
    apply qEq
    intro j _
    unfold jointAt
    grind
  rw [split]
  have x (c : J → J → Rat) : 2*tollAt T N c=q c := by
    unfold q
    rw [Rat.mul_comm,tollAt,Rat.div_mul_cancel (by grind)]
  rw [←x,←x,←x]
  unfold scaledTerms
  grind

theorem priceActual (G : Graph V) (P : V → Prop) (B : V → V → Prop)
    (positive : ∀ i x, T i → 0 ≤ f i x) (pd : 0 ≤ d)
    (sm : ∀ i, T i → 0 < listFloor S m y i ∧ listFloor S m y i ≤ σ i) :
    d*offeredPairs G P B T f ≤ 2*scaledTerms T S m d y (flowCost G P B (rawFlow σ f)) := by
  rw [expandTerms,offeredPairs,←qMul]
  apply qMono
  intro i hi
  rw [←qMul]
  apply qMono
  intro j hj
  exact rawPoint (flowNN positive hi hj) pd (sm i hi).1 (sm j hj).1 (sm i hi).2 (sm j hj).2

/-- Fixed actual numerator and coefficients. All interpolation and all
weight choices may be made on the scaledTerms side of this inequality. -/
theorem passedOffers
    (positive : ∀ i x, T i → 0 ≤ f i x) (pd : 0 < d)
    (sm : ∀ i, T i → 0 < listFloor S m y i ∧ listFloor S m y i ≤ σ i)
    (hz : d*rows T (fun i => hazard G A (f i)) ≤ extra)
    (test : scaledTerms T S m d y (flowCost G P B (rawFlow σ f))+extra < d) :
    conflictScore G P A B T f < 2 := by
  have h := priceActual G P B positive (Rat.le_of_lt pd) sm
  unfold conflictScore
  apply (Rat.mul_lt_mul_right pd).mp
  unfold offeredPairs at h
  grind

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.priceActual
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.passedOffers
