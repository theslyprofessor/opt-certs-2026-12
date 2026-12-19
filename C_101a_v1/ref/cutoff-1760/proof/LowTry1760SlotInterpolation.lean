/- Derived from SlotInterpolation.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760FlexRates
import LowTry1760FlowDone

/-! Interpolation at fixed raw contact matrix, before any upper bound
on the best price at an endpoint. -/
noncomputable section
open Classical Private617
namespace FixGraph.Front.Extension
open Replacement Inversion
set_option maxHeartbeats 5600000
set_option maxRecDepth 65000

variable {a b c t f F p q s x y z w k d e D U A B C : Rat}

private theorem positiveChord (pf : 0 < f) (pF : 0 < F)
    (kt : 0 ≤ k) (kh : k ≤ 1) (up : mix k f F ≤ y) : 0 < y := by
  have h := blendLt kt kh pf pF
  unfold mix at h up
  grind

private theorem inverseChord (pf : 0 < f) (pF : 0 < F)
    (kt : 0 ≤ k) (kh : k ≤ 1) (up : mix k f F ≤ y) :
    1/y ≤ mix k (1/f) (1/F) := by
  have py := positiveChord pf pF kt kh up
  have h := blendLe kt kh (reciprocalLine (a:=y) pf) (reciprocalLine (a:=y) pF)
  have eq := congrArg (fun r => r*y) (show 1/y*y=1 from Rat.div_mul_cancel (by grind))
  apply canR (Rat.mul_pos py py)
  unfold mix at up h ⊢
  grind

private theorem squareInv (p : 0 < y) : d/sq y = d*((1/y)*(1/y)) := by
  apply Rat.le_antisymm
  all_goals
    apply canR (Rat.mul_pos p p)
    have pm : 0 < sq y := Rat.mul_pos p p
    have e : d/sq y*sq y=d := Rat.div_mul_cancel (by grind)
    have q : 1/y*y=1 := Rat.div_mul_cancel (by grind)
    have h := congrArg (fun w => d*w*w) q
    unfold sq at e ⊢
    grind

private theorem secondChord (pf : 0 < f) (pF : 0 < F) (pd : 0 ≤ d)
    (kt : 0 ≤ k) (kh : k ≤ 1) (up : mix k f F ≤ y) :
    d/sq y ≤ mix k (d/sq f) (d/sq F) := by
  have py := positiveChord pf pF kt kh up
  have p : 0 ≤ 1/y := by rw [Rat.div_def,Rat.one_mul]; exact Rat.le_of_lt (Rat.inv_pos.mpr py)
  have l := inverseChord pf pF kt kh up
  have m := Rat.le_trans (Rat.mul_le_mul_of_nonneg_left l p)
    (Rat.mul_le_mul_of_nonneg_right l (Rat.le_trans p l))
  have r := Rat.mul_nonneg (Rat.mul_nonneg kt (show 0 ≤ 1-k by grind)) (qSquare (1/f-1/F))
  rw [squareInv py,squareInv pf,squareInv pF]
  have h : 1/y*(1/y) ≤ mix k ((1/f)*(1/f)) ((1/F)*(1/F)) := by
    unfold mix at m ⊢
    grind
  have t := Rat.mul_le_mul_of_nonneg_left h pd
  unfold mix at t ⊢
  grind

variable {V : Type} [Space V] {T S : V → Prop} {m : V → Rat} {N : V → V → Rat}

theorem interpolateScores (pf : 0 < f) (pF : 0 < F) (pd : 0 ≤ d)
    (kt : 0 ≤ k) (kh : k ≤ 1) (up : mix k f F ≤ y)
    (b : 0 ≤ tollAt T N (specialAt S d m))
    (c : 0 ≤ tollAt T N (pairAt S))
    (first : scaledTerms T S m d f N + A < d)
    (last : scaledTerms T S m d F N + B < d) (cost : C ≤ mix k A B) :
    scaledTerms T S m d y N + C < d := by
  have one := Rat.mul_le_mul_of_nonneg_right (inverseChord pf pF kt kh up) b
  have two := Rat.mul_le_mul_of_nonneg_right (secondChord pf pF pd kt kh up) c
  have h := blendLt kt kh first last
  unfold scaledTerms at h ⊢
  unfold mix at one two h cost
  grind

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.interpolateScores
