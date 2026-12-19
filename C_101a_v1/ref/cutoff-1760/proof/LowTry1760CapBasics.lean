/- Derived from CapBasics.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760Endpoints
noncomputable section
open Classical Private617
namespace FixGraph.Front.Replacement
set_option maxHeartbeats 2200000

theorem maxBoth (x y : Rat) : x ≤ max x y ∧ y ≤ max x y := by
  change x ≤ (if x≤y then y else x) ∧ y ≤ (if x≤y then y else x)
  split <;> grind

theorem minCaps (x y : Rat) : min x y ≤ x ∧ min x y ≤ y := by
  change (if x≤y then x else y) ≤ x ∧ (if x≤y then x else y) ≤ y
  split <;> grind

theorem leMinCaps {z x y : Rat} (h : z ≤ x) (k : z ≤ y) : z ≤ min x y := by
  change z ≤ if x≤y then x else y
  split <;> assumption

theorem canR {x y q : Rat} (p : 0 < q) (h : x*q ≤ y*q) : x ≤ y := by
  apply Classical.byContradiction
  intro bad
  have e := (Rat.mul_lt_mul_right p).mpr (show y<x by grind)
  grind

theorem divRight {x y c : Rat} (hy : 0 < y) :
    x/y ≤ c ↔ x ≤ c*y := by
  have e : x/y*y = x := Rat.div_mul_cancel (by grind)
  constructor
  · intro h
    have := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt hy)
    rwa [e] at this
  · intro h
    exact canR hy (by rw [e]; exact h)

theorem qInterp {x z y : Rat} (u : x<y) (l : x≤z) (r : z≤y) :
    ∃ t : Rat, 0 ≤ t ∧ t ≤ 1 ∧ mix t x y = z := by
  let t := (z-x)/(y-x)
  have p : 0 < y-x := by grind
  have e : t*(y-x) = z-x := Rat.div_mul_cancel (by grind)
  refine ⟨t,canR p ?_,canR p ?_,?_⟩
  · rw [e,Rat.zero_mul]; grind
  · rw [e,Rat.one_mul]; grind
  · unfold mix; grind

theorem blendLe {t x y a b : Rat} (lo : 0≤t) (hi : t≤1)
    (u : x≤a) (v : y≤b) : mix t x y ≤ mix t a b := by
  have p := Rat.mul_le_mul_of_nonneg_left u (show 0≤1-t by grind)
  have q := Rat.mul_le_mul_of_nonneg_left v lo
  unfold mix; grind

theorem blendLt {t x y a b : Rat} (lo : 0≤t) (hi : t≤1)
    (u : x<a) (v : y<b) : mix t x y < mix t a b := by
  by_cases z : t=0
  · rw [z]; unfold mix; grind
  have p := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt u) (show 0≤1-t by grind)
  have q := (Rat.mul_lt_mul_right (c:=t) (show 0<t by grind)).mpr v
  unfold mix; grind

theorem mixProduct {t x y a b : Rat} (lo : 0≤t) (hi : t≤1)
    (up : x ≤ y) (down : b ≤ a) :
    mix t (x*a) (y*b) ≤ mix t x y * mix t a b := by
  have c := Rat.mul_nonneg (Rat.mul_nonneg lo (show 0≤1-t by grind))
    (Rat.mul_nonneg (show 0 ≤ y-x by grind) (show 0 ≤ a-b by grind))
  unfold mix
  grind

theorem blendCap {t x y a b v w C : Rat} (lo : 0≤t) (hi : t≤1)
    (up : x ≤ y) (down : b ≤ a) (cost : 0 ≤ C)
    (l : v ≤ C*x*a) (r : w ≤ C*y*b) :
    mix t v w ≤ C*mix t x y *mix t a b := by
  have p := blendLe lo hi l r
  have q := Rat.mul_le_mul_of_nonneg_left (mixProduct lo hi up down) cost
  unfold mix at *
  grind

end FixGraph.Front.Replacement
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.blendCap
