/- Derived from LongLine.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760CapLong
import LowTry1760BlockedRate

/-! The price at a positive prefix is an affine function of d/h.
On each piece its cost is bounded by comparing only at the two ends.
The same comparison works for a constant cap and the two sum bounds. -/
noncomputable section
open Classical Private617
namespace FixGraph.Front.Extension
open Replacement Inversion
set_option maxHeartbeats 4500000
set_option maxRecDepth 64000

theorem lineBlend {x y z a d w b c t k g R : Rat}
    (lo : 0 ≤ k) (hi : k ≤ 1) (inc : x ≤ y) (dec : c ≤ b)
    (pn : 0 ≤ a+d*x) (pd : 0 ≤ d)
    (mixT : mix k x y = t) (mixZ : mix k b c ≤ z)
    (left : g*(1-R*x) ≤ (a+d*x)*(b-w))
    (right : g*(1-R*y) ≤ (a+d*y)*(c-w)) :
    g*(1-R*t) ≤ (a+d*t)*(z-w) := by
  have incd := Rat.mul_le_mul_of_nonneg_left inc pd
  have m := mixProduct lo hi (show a+d*x ≤ a+d*y by grind) (show c-w ≤ b-w by grind)
  have le := blendLe lo hi left right
  have pos : 0 ≤ a+d*t := by
    have h := Rat.mul_nonneg lo (show 0 ≤ d*y-d*x by grind)
    rw [←mixT]
    unfold mix
    grind
  have h := Rat.mul_le_mul_of_nonneg_left mixZ pos
  rw [←mixT] at h ⊢
  unfold mix at *
  grind

theorem lineInitial {t b S a d z w g R : Rat}
    (pt : 0 ≤ t) (pS : 0 < S) (le : t ≤ S)
    (pz : b-t ≤ z) (pa : 0 ≤ a) (pd : 0 ≤ d)
    (left : g ≤ a*(b-w))
    (right : g*(1-R*S) ≤ (a+d*S)*(b-S-w)) :
    g*(1-R*t) ≤ (a+d*t)*(z-w) := by
  obtain ⟨k,lo,hi,e⟩ := qInterp pS pt le
  apply lineBlend lo hi (Rat.le_of_lt pS) (show b-S ≤ b by grind) (by grind) pd e
    (by unfold mix at *; grind) _ right
  grind

theorem lineLast {t V S a d z w g R : Rat}
    (le : S ≤ t) (pz : V ≤ z) (vw : w ≤ V) (pa : 0 ≤ a+d*S) (pd : 0 ≤ d)
    (pg : 0 ≤ g) (pr : 0 ≤ R)
    (last : g*(1-R*S) ≤ (a+d*S)*(V-w)) :
    g*(1-R*t) ≤ (a+d*t)*(z-w) := by
  have x := Rat.mul_le_mul_of_nonneg_left le (Rat.mul_nonneg pg pr)
  have y := Rat.mul_le_mul_of_nonneg_left pz pa
  have q := Rat.mul_le_mul_of_nonneg_right le (Rat.mul_nonneg pd (show 0 ≤ z-w by grind))
  grind

theorem lineBasic {t V b a d z w g R : Rat}
    (pt : 0 ≤ t) (vb : V < b) (vw : w ≤ V) (pz : V ≤ z)
    (z0 : b-t ≤ z) (pa : 0 ≤ a) (pd : 0 ≤ d)
    (pg : 0 ≤ g) (pr : 0 ≤ R)
    (left : g ≤ a*(b-w))
    (right : g*(1-R*(b-V)) ≤ (a+d*(b-V))*(V-w)) :
    g*(1-R*t) ≤ (a+d*t)*(z-w) := by
  have pS : 0 < b-V := by grind
  by_cases sm : t ≤ b-V
  · exact lineInitial pt pS sm z0 pa pd left (by rw [show b-(b-V)=V by grind]; exact right)
  have q := Rat.mul_nonneg pd (Rat.le_of_lt pS)
  exact lineLast (by grind) pz vw (by grind) pd pg pr right

structure Chord (b T S V z t : Rat) : Prop where
  low : b-t ≤ z
  high : V ≤ z
  edge : T < S
  dec : V < b-T
  mid : T ≤ t → t ≤ S → ∃ k, 0 ≤ k ∧ k ≤ 1 ∧ mix k T S=t ∧ mix k (b-T) V ≤ z

theorem Chord.half {t V T S b a d z w g R : Rat} (c : Chord b T S V z t)
    (pt : 0 < T) (vw : w ≤ V) (pa : 0 ≤ a) (pd : 0 ≤ d)
    (pg : 0 ≤ g) (pr : 0 ≤ R) (ge : T ≤ t)
    (left : g*(1-R*T) ≤ (a+d*T)*(b-T-w))
    (right : g*(1-R*S) ≤ (a+d*S)*(V-w)) :
    g*(1-R*t) ≤ (a+d*t)*(z-w) := by
  have inc := c.edge
  by_cases sm : t ≤ S
  · obtain ⟨k,lo,hi,e,p⟩ := c.mid ge sm
    have q := Rat.mul_nonneg pd (Rat.le_of_lt pt)
    exact lineBlend lo hi (Rat.le_of_lt inc) (Rat.le_of_lt c.dec) (by grind) pd e p left right
  have q := Rat.mul_nonneg pd (show 0 ≤ S by grind)
  exact lineLast (by grind) c.high vw (by grind) pd pg pr right

theorem Chord.all {t V T S b a d z w g R : Rat} (c : Chord b T S V z t)
    (nt : 0 ≤ t) (pt : 0 < T) (vw : w ≤ V) (pa : 0 ≤ a) (pd : 0 ≤ d)
    (pg : 0 ≤ g) (pr : 0 ≤ R)
    (start : g ≤ a*(b-w))
    (left : g*(1-R*T) ≤ (a+d*T)*(b-T-w))
    (right : g*(1-R*S) ≤ (a+d*S)*(V-w)) :
    g*(1-R*t) ≤ (a+d*t)*(z-w) := by
  by_cases l : t ≤ T
  · exact lineInitial nt pt l c.low pa pd start left
  · exact c.half pt vw pa pd pg pr (by grind) left right

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Chord.all
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.lineBasic
