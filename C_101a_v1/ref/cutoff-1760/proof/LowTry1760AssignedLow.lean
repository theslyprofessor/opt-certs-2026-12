/- Derived from AssignedLow.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760SingleList
import LowTry1760SevenChord

/-! The assigned heavy floor is a minimum of three concave branches.
    The first branch agrees with the inactive price at σ. -/
noncomputable section
open Classical Private617 FixGraph.Front.Inversion FixGraph.Front.Replacement
namespace FixGraph.Front.Extension
set_option maxHeartbeats 5100000
set_option maxRecDepth 64000

variable {σ e η U D x y k a b c d : Rat}

def assignFloor (σ e U η D : Rat) := baseWidth σ e U η-σ+η-D

theorem lowTop (σ e η U D x : Rat) :
    lowPrice σ e η U D x ≤ assignFloor σ e U η D := by
  have lo := (minCaps (1-σ-e-(U+η)/(2*σ-e)) (1-x-e-(U+η)/(2*x-e))).1
  have by' := (minCaps (min (1-σ-e-(U+η)/(2*σ-e)) (1-x-e-(U+η)/(2*x-e))+η)
     (1-x-e-U/(2*x-e))).1
  unfold lowPrice assignFloor baseWidth
  grind

theorem lowSigma (peak : e < 2*σ) (slope : 2*σ-e ≤ 1) (nn : 0 ≤ η) :
    lowPrice σ e η U D σ = assignFloor σ e U η D := by
  have p : 0 < 2*σ-e := by grind
  have f : (U+η)/(2*σ-e)*(2*σ-e)=U+η := Rat.div_mul_cancel (by grind)
  have s : U/(2*σ-e)*(2*σ-e)=U := Rat.div_mul_cancel (by grind)
  have d := Rat.mul_le_mul_of_nonneg_left slope nn
  have z : U/(2*σ-e)+η ≤ (U+η)/(2*σ-e) := canR p (by grind)
  unfold lowPrice assignFloor baseWidth
  simp only [Rat.min_def]
  grind

theorem minBlends (lo : 0 ≤ k) (hi : k ≤ 1) :
    mix k (min a b) (min c d) ≤ min (mix k a c) (mix k b d) :=
  leMinCaps (blendLe lo hi (minCaps _ _).1 (minCaps _ _).1)
    (blendLe lo hi (minCaps _ _).2 (minCaps _ _).2)

theorem branchMix (lo : 0 ≤ k) (hi : k ≤ 1) (xy : y ≤ x)
    (pos : e < 2*y) (nn : 0 ≤ U) :
    mix k (1-x-e-U/(2*x-e)) (1-y-e-U/(2*y-e)) ≤
      1-mix k x y-e-U/(2*mix k x y-e) := by
  have f : Falling k (2*mix k x y-e) (2*x-e) (2*y-e) :=
    ⟨by grind,by grind,by unfold mix; grind⟩
  have right := scaleAlong nn (f.inverse lo hi)
  simp only [Rat.div_def,mix] at right ⊢
  grind

theorem lowMix (lo : 0 ≤ k) (hi : k ≤ 1) (xy : y ≤ x)
    (pos : e < 2*y) (nn : 0 ≤ U) (pn : 0 ≤ η) :
    mix k (lowPrice σ e η U D x) (lowPrice σ e η U D y) ≤
      lowPrice σ e η U D (mix k x y) := by
  let t := 1-σ-e-(U+η)/(2*σ-e)
  let f := fun z => min t (1-z-e-(U+η)/(2*z-e))
  let g := fun z => 1-z-e-U/(2*z-e)
  have left : mix k (f x) (f y) ≤ f (mix k x y) := by
    unfold f
    have a := branchMix lo hi xy pos (show 0 ≤ U+η by grind)
    apply leMinCaps
    · exact Rat.le_trans (blendLe lo hi (minCaps _ _).1 (minCaps _ _).1) (flatLe _ _)
    exact Rat.le_trans (blendLe lo hi (minCaps _ _).2 (minCaps _ _).2) a
  have right : mix k (g x) (g y) ≤ g (mix k x y) := branchMix lo hi xy pos nn
  have mark (z : Rat) : lowPrice σ e η U D z=min (f z+η) (g z)-D := rfl
  have l : mix k (f x+η) (f y+η) ≤ f (mix k x y)+η := by
    unfold mix at left ⊢
    grind
  have line : mix k (min (f x+η) (g x)) (min (f y+η) (g y)) ≤
      min (f (mix k x y)+η) (g (mix k x y)) :=
    leMinCaps (Rat.le_trans (blendLe lo hi (minCaps _ _).1 (minCaps _ _).1) l)
      (Rat.le_trans (blendLe lo hi (minCaps _ _).2 (minCaps _ _).2) right)
  rw [mark,mark,mark]
  unfold mix at line ⊢
  grind

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.lowMix
