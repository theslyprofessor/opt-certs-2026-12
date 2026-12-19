/- Derived from ChordRate.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760Seven
import LowTry1760CapBasics

/-! Convexity along a segment. All seven nonnegative weights are fixed.
No minimization over endpoint policies takes place inside an interval. -/
noncomputable section
open Classical Private617
namespace FixGraph.Front.Extension
open Replacement Inversion
set_option maxHeartbeats 4500000
set_option maxRecDepth 64000


structure Along (k x a b : Rat) : Prop where
  nonneg : 0 ≤ x
  start : 0 ≤ a
  inc : a ≤ b
  pay : x ≤ mix k a b

structure Falling (k x a b : Rat) : Prop where
  pos : 0 < b
  dec : b ≤ a
  lower : mix k a b ≤ x

variable {k x y a b c d : Rat}

theorem mixBound (lo : 0 ≤ k) (hi : k ≤ 1) (h : b ≤ a) :
    b ≤ mix k a b ∧ mix k a b ≤ a := by
  have u := Rat.mul_le_mul_of_nonneg_left h lo
  have v := Rat.mul_le_mul_of_nonneg_left h (show 0 ≤ 1-k by grind)
  unfold mix; grind

theorem blendPos (lo : 0 ≤ k) (hi : k ≤ 1) (pa : 0 ≤ a) (pb : 0 ≤ b) :
    0 ≤ mix k a b := by
  have u := Rat.mul_nonneg lo pb
  have v := Rat.mul_nonneg (show 0 ≤ 1-k by grind) pa
  unfold mix; grind

theorem Along.product (lo : 0 ≤ k) (hi : k ≤ 1)
    (f : Along k x a b) (g : Along k y c d) :
    Along k (x*y) (a*c) (b*d) := by
  obtain ⟨px,pa,ab,u⟩ := f
  obtain ⟨py,pc,cd,v⟩ := g
  have pb := Rat.le_trans pa ab
  have r := Rat.mul_le_mul_of_nonneg_right u py
  have s := Rat.mul_le_mul_of_nonneg_left v (blendPos lo hi pa pb)
  have w := Rat.mul_nonneg (Rat.mul_nonneg lo (show 0 ≤ 1-k by grind))
    (Rat.mul_nonneg (show 0 ≤ b-a by grind) (show 0 ≤ d-c by grind))
  refine ⟨Rat.mul_nonneg px py,Rat.mul_nonneg pa pc,?_,?_⟩
  · exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ab pc) (Rat.mul_le_mul_of_nonneg_left cd pb)
  · apply Rat.le_trans (Rat.le_trans r s)
    unfold mix
    grind

theorem Falling.inverse (lo : 0 ≤ k) (hi : k ≤ 1)
    (f : Falling k x a b) : Along k (1/x) (1/a) (1/b) := by
  obtain ⟨pb,ba,ub⟩ := f
  have px : 0 < x := by have := (mixBound lo hi ba).1; grind
  have pa : 0 < a := by grind
  have ia : 1/a*a=1 := Rat.div_mul_cancel (by grind)
  have ib : 1/b*b=1 := Rat.div_mul_cancel (by grind)
  have u : 0 ≤ 1/a := canR pa (by grind)
  have v : 0 ≤ 1/b := canR pb (by grind)
  have ab : 1/a ≤ 1/b := by
    have l := Rat.mul_le_mul_of_nonneg_left ba u
    exact canR pb (by grind)
  have left := mixProduct lo hi ab ba
  rw [ia,ib,show mix k 1 1=1 by unfold mix; grind] at left
  have next := Rat.mul_le_mul_of_nonneg_left ub (blendPos lo hi u v)
  have ix : 1/x*x=1 := Rat.div_mul_cancel (by grind)
  exact ⟨canR px (by grind),u,ab,(divRight px).mpr (Rat.le_trans left next)⟩

theorem alongDiv {r u v : Rat} (lo : 0 ≤ k) (hi : k ≤ 1)
    (f : Along k r u v) (p : Falling k x a b) (q : Falling k y c d) :
    Along k (r/(x*y)) (u/(a*c)) (v/(b*d)) := by
  have e := Along.product lo hi f
    (Along.product lo hi (p.inverse lo hi) (q.inverse lo hi))
  have eq (R X Y : Rat) (px : 0 < X) (py : 0 < Y) :
      R/(X*Y) = R*(1/X*(1/Y)) := by
    have pos := Rat.mul_pos px py
    have n : R/(X*Y)*(X*Y)=R := Rat.div_mul_cancel (by grind)
    have u := congrArg (fun w => w*R*(1/Y)*Y) (show 1/X*X=1 from Rat.div_mul_cancel (by grind))
    have v' := congrArg (fun w => w*R) (show 1/Y*Y=1 from Rat.div_mul_cancel (by grind))
    exact Rat.le_antisymm (canR pos (by grind)) (canR pos (by grind))
  have py : 0 < y := by
    have z := (mixBound lo hi q.dec).1
    have u₀ := q.pos
    have u₁ := q.lower
    grind
  have px : 0 < x := by
    have z := (mixBound lo hi p.dec).1
    have u₀ := p.pos
    have u₁ := p.lower
    grind
  rw [eq r x y px py,eq u a c (by have := p.pos; have := p.dec; grind)
    (by have := q.pos; have := q.dec; grind),eq v b d p.pos q.pos]
  exact e

theorem scaleAlong (w : 0 ≤ y) (f : Along k x a b) :
    y*x ≤ mix k (y*a) (y*b) := by
  have t := Rat.mul_le_mul_of_nonneg_left f.pay w
  unfold mix at *
  grind

theorem plusChord (f : x ≤ mix k a b) (g : y ≤ mix k c d) :
    x+y ≤ mix k (a+c) (b+d) := by
  unfold mix at *
  grind

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.alongDiv
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Falling.inverse
