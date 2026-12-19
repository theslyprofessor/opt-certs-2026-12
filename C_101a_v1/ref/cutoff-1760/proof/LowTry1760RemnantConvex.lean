/- Derived from RemnantConvex.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760RemnantEnvelope

/-! Monotonicity and endpoint interpolation of the exact rounded
    remnant. The top guard is part of rowOK and ensures that the
    upper discount endpoint is not below the lower one. -/
noncomputable section
open Classical Private617 FixGraph.Front.Replacement
namespace FixGraph.Front.Extension
set_option maxHeartbeats 4600000

variable {v : Row} {e j p x y k : Rat}

private theorem foldZero (x y : Rat) :
    max (max 0 x) (max 0 y) = max 0 (max x y) := by
  simp only [Rat.max_def]
  grind

theorem remnantLines (g : LightGuard v e) (pe : 0 ≤ e)
    (ok : capOk v e j p = true) (top : 2*v.l < v.V) :
    UpLines (remnant v e j p) := by
  have alt := discountLines g pe top ok
  simp only [capOk,decide_eq_true_eq] at ok
  have cp := Rat.le_trans (Rat.le_trans (Rat.le_of_lt ok.1) ok.2.1) ok.2.2
  have bp := fullLines g pe cp
  have core : UpLines (lightPrice v e j p) := by
    apply (bp.join alt).same
    intro z
    unfold lightPrice
    exact foldZero _ _
  have pt := (floorRange g pe g.high).1
  have rn : 0 ≤ (load v e j p).cap*e/activeFloor v e := by
    apply canR pt
    rw [Rat.div_mul_cancel (by grind),Rat.zero_mul]
    exact Rat.mul_nonneg cp pe
  apply (core.add (UpLines.linear rn)).same
  intro z
  rw [remnantEq]
  simp only [Rat.div_def]
  grind

theorem remnantConvex (g : LightGuard v e) (pe : 0 ≤ e)
    (ok : capOk v e j p = true) (top : 2*v.l < v.V)
    (px : 0 ≤ x) (py : 0 ≤ y) (lo : 0 ≤ k) (hi : k ≤ 1) :
    remnant v e j p (mix k x y) ≤ mix k (remnant v e j p x) (remnant v e j p y) :=
  (remnantLines g pe ok top).convex px py lo hi

theorem remnantMono (g : LightGuard v e) (pe : 0 ≤ e)
    (ok : capOk v e j p = true) (top : 2*v.l < v.V) (px : 0 ≤ x) (le : x ≤ y) :
    remnant v e j p x ≤ remnant v e j p y :=
  (remnantLines g pe ok top).mono px le

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.remnantConvex
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.remnantMono
