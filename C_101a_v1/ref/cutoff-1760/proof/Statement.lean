import LowTry1760Match

open Classical
noncomputable section
namespace Independent

theorem all_large (r : Nat) (hr : 1760 ≤ r)
    (paint : {e : Fin (r^2+1) × Fin (r^2+1) // e.1 < e.2} → Fin r) :
    ∃ A : List (Fin (r^2+1)), A.Nodup ∧ A.length = r+1 ∧
    ((List.finRange r).filter fun j =>
      decide (∃ x ∈ A, ∃ y ∈ A, ∃ h : x < y, paint ⟨(x,y),h⟩ = j)).length ≤ r-1 := by
  obtain ⟨k,⟨_,h⟩,_,ub⟩ := Check101a.cutoff
  exact h r (Nat.le_trans ub hr) paint

set_option pp.fullNames true
#check all_large
#print axioms all_large
#print axioms Proof1760.uniform
#print axioms Check101a.cutoff
#print axioms Balanced.cutoff1760
#print axioms Balanced.threeRow1750
#print axioms Private617.Rank.HighDeck.three
#print axioms Proof1760.rankApplies
#print axioms Private617.Rank.Regions.direct
#print axioms FixGraph.Front.Inversion.affEnds
#print axioms FixGraph.Front.Replacement.refinedBudget
end Independent

