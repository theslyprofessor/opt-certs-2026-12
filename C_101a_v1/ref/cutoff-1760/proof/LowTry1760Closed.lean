/- Derived from Cutoff.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowHighRankCover
import LowTailSwitch
import LowTry1760LockRow
import LowTry1760NoLock
import Counting
import LowTry1760Schedule
import LowThreeRow1750

open Classical Private617 FixGraph FixGraph.Front
namespace Balanced
set_option maxHeartbeats 5500000
set_option maxRecDepth 64000

theorem cutoff1760 {V C : Type} [Space V] [Space C]
    (c : V → V → C) (s : ∀ x y, c x y = c y x) (r : Nat)
    (hr : 1760 ≤ r) (n : num V = (r:Int)*r+1) (colors : num C = (r:Int)) :
    Omission c r := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨j,P,b,F,q,total,seed,_⟩ := threeRow1750 c s r (by omega) n colors bad
  have caps := enough s bad
  obtain ⟨profile,tail⟩ := raw_profile (by omega) total seed q.nonneg q.desc q.zero
  have reduce (h : (36:Rat)/1000 < rawRow r b 3) : rawTail r b 3 < 564/1000 := by
    have hz := third_large (by omega) q.desc h
    have strong := Private617.Rank.HighCells.covered.three F (caps j) (by omega) n q hz
    exact high_tail (by omega) total strong
  have hit := Proof1760.rankApplies profile tail reduce
  have narrow := residual c s j r hr colors caps (pickRow F (by omega) hr q hit)
  have locked := lockRow c s j r hr n colors caps F narrow
  exact Extension.noLock hr n F (caps j) (Replacement.layerTangents c s j colors caps) locked

end Balanced
set_option pp.fullNames true in
#print axioms Balanced.cutoff1760
