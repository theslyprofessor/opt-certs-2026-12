/- Derived from SlotQuota.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760BlockedPrice
import LowTry1760OrdinaryBill
import LowTry1760LongTerms

noncomputable section
open Classical Private617
namespace FixGraph.Front.Extension
open Replacement Inversion
set_option maxHeartbeats 5100000
set_option maxRecDepth 62000

variable {v : Row} {e j p b d m D h Y : Rat}

/-- A single replacement multiplier used even for rows not called upon. -/
def serviceRate (v : Row) (e j p b d m : Rat) :=
  let τ := load v e j p
  min (min τ.cap (if b < v.l then capAt v e j p b else τ.cap))
    (min (τ.c*(d+m)) (τ.base*m+τ.perA*d))

private theorem paidMin {x y a : Rat}
    (left : h ≤ a+Y*x) (right : h ≤ a+Y*y) : h ≤ a+Y*min x y := by
  change h ≤ a+Y*(if x≤y then x else y)
  split <;> assumption

theorem BlockedRate.combine (a : BlockedRate v e j p b d m D h Y) :
    h ≤ blockedLoss v e j p d m D + Y*serviceRate v e j p b d m := by
  apply paidMin _ (paidMin a.unit a.affine)
  apply paidMin a.abs
  split
  · exact a.disc (by assumption)
  exact a.abs

theorem linearLimits (v : Row) (e j p b d m : Rat) :
    let τ := load v e j p
    serviceRate v e j p b d m ≤ τ.c*(d+m) ∧
    serviceRate v e j p b d m ≤ τ.base*m+τ.perA*d := by
  intro τ
  unfold serviceRate
  exact ⟨Rat.le_trans (minCaps _ _).2 (minCaps _ _).1,
    Rat.le_trans (minCaps _ _).2 (minCaps _ _).2⟩

theorem Marked.service (g : Marked v e j p) (guard : ZeroGuards v e)
    (pd : 0 ≤ d) (pm : 0 ≤ m) (b : Rat) :
    ServiceCap v e j p b (serviceRate v e j p b d m) := by
  obtain ⟨cap,base,per,c⟩ := g.positive guard
  refine ⟨?_,Rat.le_trans (minCaps _ _).1 (minCaps _ _).1,?_⟩
  · refine leMinCaps (leMinCaps cap ?_) (leMinCaps (Rat.mul_nonneg c (by grind)) ?_)
    · split
      · rename_i lt
        have x := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt lt) (Rat.le_of_lt g.pos)
        have y := guard.below
        have r := g.room
        have pos : 0 < 1-(v.m+e)/2-j*b := by grind
        dsimp only [capAt]
        exact Rat.le_trans (nonnegQuot (Rat.le_of_lt guard.mass) pos)
          (Rat.le_trans (maxBoth _ _).1 (maxBoth _ _).2)
      exact cap
    have m1 := Rat.mul_nonneg base pm
    have d1 := Rat.mul_nonneg per pd
    grind
  intro lt
  dsimp only [serviceRate]
  rw [if_pos lt]
  exact Rat.le_trans (minCaps _ _).1 (minCaps _ _).2

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.BlockedRate.combine
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Marked.service
