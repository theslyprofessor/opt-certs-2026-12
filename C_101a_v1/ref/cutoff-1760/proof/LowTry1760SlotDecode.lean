/- Derived from SlotDecode.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760PairQuote
noncomputable section
open Classical Private617
namespace FixGraph.Front.Inversion
open Replacement
set_option maxHeartbeats 5300000
set_option maxRecDepth 58000

def testedWeights : List Rat := [6,7,8,9,10,11,12,13,14,15,16,17,18,19]

theorem weightRange {i : Rat} (m : i ∈ testedWeights) : 0 < i/20 ∧ i/20 ≤ 1 := by
  simp only [testedWeights,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

def pairCheck (U e eta high K b a g Q cap total C d E y extra : Rat) : Bool :=
  let Z := pairCeiling U e eta high K b a g Q C
  decide ((C-Z)/E+Z/min y E+d*g/sq y+extra < d) ||
  testedWeights.any (fun i =>
    let t := i/20
    let w := t*(E-e)
    let j := min 1 (w/y)
    decide (w ≥ d ∧
      pairTier U e eta high K Q (min (a*Q) (cap*total)) a t j/w +
        Z*max 0 (1/y-1/w)+g*max 0 (d/sq y-sq j/w)+extra < d))

theorem pairDecoded {U e eta high K b a g Q cap total C d E y extra : Rat}
    (ok : pairCheck U e eta high K b a g Q cap total C d E y extra = true) :
    PairQuote U e eta high K b a g Q cap total C d E y extra := by
  simp only [pairCheck,Bool.or_eq_true,List.any_eq_true,decide_eq_true_eq] at ok
  rcases ok with left|⟨i,mem,h⟩
  · exact Or.inl left
  have r := weightRange mem
  exact Or.inr ⟨i/20,r.1,r.2,h⟩

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.pairDecoded
