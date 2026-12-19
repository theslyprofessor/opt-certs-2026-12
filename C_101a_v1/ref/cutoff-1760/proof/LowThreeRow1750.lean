import LowNewRankCover
import LowNewColouring

/- Refinement of the three-row step of Robert F. Tilley Jr.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931, Apache-2.0.
This is a necessary condition on a counterexample. -/
open FixGraph FixGraph.Front Private617
namespace Balanced

theorem threeRow1750 {V C : Type} [Space V] [Space C]
    (c : V → V → C) (sym : ∀ x y, c x y = c y x) (r : Nat)
    (hr : 1750 ≤ r) (n : num V = (r:Int)*r+1) (colors : num C = (r:Int))
    (bad : ¬ Omission c r) :
    ∃ j P b, Frame (layer c sym j) P r ∧
      Ranking P (fun i => (r:Int) - size (sole (layer c sym j) P i)) r b ∧
      rawSum b r < (r:Int) ∧
      417*((r:Int)-1) < 1000*rawSum b 3 ∧
      1000*(rawSum b r - rawSum b 3) < 583*((r:Int)-1) := by
  obtain ⟨caps,j,P,b,F,ranked,small⟩ := (dichotomy c sym r (by omega) n colors).resolve_left bad
  have large := Private617.Rank.NewCells.covered.three F (caps j) hr n ranked
  exact ⟨j,P,b,F,ranked,small,large,by omega⟩

end Balanced
set_option pp.fullNames true
#check Balanced.threeRow1750
#print axioms Balanced.threeRow1750

