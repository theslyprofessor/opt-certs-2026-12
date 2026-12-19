/- Derived from WindowCurve.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760SevenChord
import LowTry1760RemnantLines

noncomputable section
open Classical Private617
namespace FixGraph.Front.Extension
open Replacement Inversion
set_option maxHeartbeats 4500000
set_option maxRecDepth 64000


structure Curve where
  F : Rat
  low : Rat
  τ : Rat
  rate : Rat
  toll : Rat → Rat
  pl : 0 < low
  fl : low ≤ F
  pt : 0 < τ
  slope : 0 < rate
  over : UpLines toll

namespace Curve
variable (c : Curve)

def corner := c.τ + (c.F-c.low)/c.rate
def width (w : Rat) := max c.low (c.F-c.rate*max 0 (w-c.τ))
def endW (z : Rat) := min z c.corner

theorem cornerEq : c.rate*(c.corner-c.τ)=c.F-c.low := by
  have h := c.slope
  have e : (c.F-c.low)/c.rate*c.rate=c.F-c.low := Rat.div_mul_cancel (by grind)
  unfold corner; grind

theorem past : c.τ ≤ c.corner := by
  have h := c.fl
  exact canR c.slope (by have := c.cornerEq; grind)

theorem positive (w : Rat) : 0 < c.width w := by
  have f := (maxBoth c.low (c.F-c.rate*max 0 (w-c.τ))).1
  have p := c.pl
  unfold width
  grind

theorem origin : c.width 0=c.F := by
  have p := c.pt
  have q := c.fl
  simp only [width,Rat.max_def]
  split <;> split <;> grind

variable {x y k z w : Rat}
theorem before (l : x ≤ c.corner) : c.width x = c.F-c.rate*max 0 (x-c.τ) := by
  have p := c.past
  have a : max 0 (x-c.τ) ≤ c.corner-c.τ := by
    rw [Rat.max_def]; split <;> grind
  have q := Rat.mul_le_mul_of_nonneg_left a (Rat.le_of_lt c.slope)
  rw [c.cornerEq] at q
  unfold width
  rw [Rat.max_def]; split <;> grind

theorem after (l : c.corner ≤ x) : c.width x = c.low := by
  have a := (maxBoth 0 (x-c.τ)).2
  have q := Rat.mul_le_mul_of_nonneg_left (show c.corner-c.τ ≤ max 0 (x-c.τ) by grind)
    (Rat.le_of_lt c.slope)
  rw [c.cornerEq] at q
  unfold width
  rw [Rat.max_def]; split <;> grind

theorem down (l : x ≤ y) : c.width y ≤ c.width x := by
  have m : max 0 (x-c.τ) ≤ max 0 (y-c.τ) := by simp only [Rat.max_def]; grind
  have u := Rat.mul_le_mul_of_nonneg_left m (Rat.le_of_lt c.slope)
  have h (a b d : Rat) (s : a ≤ b) : max d a ≤ max d b := by simp only [Rat.max_def]; grind
  exact h _ _ _ (by grind)

theorem drop (lo : 0 ≤ k) (hi : k ≤ 1) (up : x ≤ y) (pre : y ≤ c.corner) :
    Falling k (c.width (mix k x y)) (c.width x) (c.width y) := by
  refine ⟨c.positive _,c.down up,?_⟩
  rw [c.before (Rat.le_trans up pre), c.before pre]
  have u := blendLe lo hi (maxBoth 0 (x-c.τ)).1 (maxBoth 0 (y-c.τ)).1
  have v := blendLe lo hi (maxBoth 0 (x-c.τ)).2 (maxBoth 0 (y-c.τ)).2
  have w : max 0 (mix k x y-c.τ) ≤ mix k (max 0 (x-c.τ)) (max 0 (y-c.τ)) := by
    rw [Rat.max_def]
    unfold mix at *
    split <;> grind
  have q := Rat.mul_le_mul_of_nonneg_left w (Rat.le_of_lt c.slope)
  exact Rat.le_trans (b:=c.F-c.rate*max 0 (mix k x y-c.τ))
    (by unfold mix at *; grind) (maxBoth _ _).2

theorem onto (nz : 0 ≤ z) :
    0 ≤ c.endW z ∧ c.endW z ≤ z ∧ c.endW z ≤ c.corner ∧
    c.width (c.endW z) = c.width z ∧ z-c.endW z=max 0 (z-c.corner) := by
  have a := c.pt
  have b := c.past
  unfold endW
  rw [Rat.min_def,Rat.max_def]
  split
  · grind
  · rw [c.after Rat.le_refl,c.after (x:=z) (by grind)]
    grind

end Curve
end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Curve.drop
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Curve.onto
