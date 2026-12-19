/- Derived from SlotChord.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760ResidualBill
import LowTry1760SpecialShare
noncomputable section
open Classical Private617
namespace FixGraph.Front.Extension
open Replacement Inversion
set_option maxHeartbeats 5600000
set_option maxRecDepth 65000

variable {a b c t f F p q s x y z w k d e D U A B C : Rat}

theorem maxUnder (u : a ≤ c) (v : b ≤ c) : max a b ≤ c := by
  change (if a ≤ b then b else a) ≤ c
  split <;> assumption

/-- Positive part with a nonnegative threshold is below the chord from zero. -/
theorem partChord (pt : 0 ≤ t) (kt : 0 ≤ k) (kh : k ≤ 1) (eq : z=k*w) :
    max 0 (z-t) ≤ k*max 0 (w-t) := by
  have h := Rat.mul_nonneg (show 0 ≤ 1-k by grind) pt
  have m := Rat.mul_le_mul_of_nonneg_left (maxBoth 0 (w-t)).2 kt
  exact maxUnder (Rat.mul_nonneg kt (maxBoth _ _).1) (by grind)

theorem liftPart (pt : 0 ≤ t) (kt : 0 ≤ k) (kh : k ≤ 1) (eq : z=k*w)
    (pc : 0 ≤ c) :
    0 ≤ c*max 0 (z-t) ∧ c*max 0 (z-t) ≤ k*(c*max 0 (w-t)) := by
  have h := Rat.mul_le_mul_of_nonneg_left (partChord pt kt kh eq) pc
  exact ⟨Rat.mul_nonneg pc (maxBoth _ _).1,by grind⟩

private theorem riseRatio (pb : 0 < b) (pq : 0 ≤ q)
    (pz : 0 ≤ z) (up : z ≤ w) :
    1-q/(2*(z+b)) ≤ 1-q/(2*(w+b)) := by
  have z0 : 0 < 2*(z+b) := by grind
  have w0 : 0 < 2*(w+b) := by grind
  have h : q/(2*(w+b))*(2*(w+b)) = q := Rat.div_mul_cancel (by grind)
  have n : 0 ≤ q/(2*(w+b)) := Rat.le_of_mul_le_mul_right (by grind) w0
  have y := Rat.mul_le_mul_of_nonneg_left (show 2*(z+b) ≤ 2*(w+b) by grind) n
  have l : q/(2*(z+b))*(2*(z+b)) = q := Rat.div_mul_cancel (by grind)
  apply canR z0
  grind

theorem chordPrice (pb : 0 < b) (pq : 0 ≤ q)
    (pz : 0 ≤ z) (up : z ≤ w) (kt : 0 ≤ k)
    (nn : 0 ≤ A) (step : A ≤ k*B)
    (pu : 0 ≤ U) (bill : B*(1-q/(2*(w+b))) ≤ U) :
    A*(1-q/(2*(z+b))) ≤ k*U := by
  have lo := Rat.mul_le_mul_of_nonneg_left (riseRatio pb pq pz up) nn
  have hi := Rat.mul_le_mul_of_nonneg_left bill kt
  by_cases cond : 0 ≤ 1-q/(2*(w+b))
  · have t := Rat.mul_le_mul_of_nonneg_right step cond
    grind
  have h := Rat.mul_nonneg nn (show 0 ≤ -(1-q/(2*(w+b))) by grind)
  have p := Rat.mul_nonneg kt pu
  grind

variable {v : Row} {j : Rat}

theorem peakWidth (g : LightGuard v e) (pe : 0 ≤ e)
    (kt : 0 ≤ k) (kh : k ≤ 1) (eq : w=(1-k)*s) :
    mix k (F-paidPeak v e s s) F ≤ F-paidPeak v e s w := by
  have a := g.pFull
  have b : clipN v e ≤ v.q := (minCaps _ _).1
  have h : 0 ≤ peakT v e := by unfold peakT; grind
  have part := partChord h (show 0 ≤ 1-k by grind) (show 1-k ≤ 1 by grind) eq
  have paid := Rat.mul_le_mul_of_nonneg_left part (maxBoth 0 (peakSlope v e s)).1
  unfold mix paidPeak
  grind

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.peakWidth
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.chordPrice
