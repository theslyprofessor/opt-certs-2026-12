/- Derived from SlotTransition.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760SlotResidual
import LowTry1760SlotInterpolation

noncomputable section
open Classical Private617
namespace FixGraph.Front.Extension
open Replacement Inversion
set_option maxHeartbeats 5600000
set_option maxRecDepth 65000

variable {a b c t f F p q s x y z w k d e D U A B C : Rat}
variable {v : Row}

def pairWidth (v : Row) (e w : Rat) := 1-v.a-2*v.l-paidPeak v e v.s w
def pairFull (v : Row) := 1-v.a-2*v.l

theorem pairSpan (g : LightGuard v e) (pe : 0 ≤ e) (lo : 0 ≤ w) (hi : w ≤ v.s) :
    ∃ t : Rat, 0 ≤ t ∧ t ≤ 1 ∧ v.s-w=t*v.s ∧
      mix t (pairWidth v e v.s) (pairFull v) ≤ pairWidth v e w := by
  have ps : 0 < v.s := by have := g.sigma; grind
  obtain ⟨t,kt,kh,eq⟩ := qInterp ps (show 0 ≤ v.s-w by grind) (show v.s-w ≤ v.s by grind)
  unfold mix at eq
  exact ⟨t,kt,kh,by grind,peakWidth (F:=pairFull v) (w:=w) (s:=v.s) g pe kt kh (by grind)⟩

theorem pairPositive (g : LightGuard v e) (pe : 0 ≤ e) (lo : 0 ≤ w) (hi : w ≤ v.s)
    (pf : 0 < pairWidth v e v.s) (pF : 0 < pairFull v) :
    0 < pairWidth v e w := by
  obtain ⟨t,kt,kh,_,mixW⟩ := pairSpan g pe lo hi
  have h := blendLt kt kh pf pF
  unfold mix at h mixW
  grind

variable {V : Type} [Space V] {T S : V → Prop} {m : V → Rat} {N : V → V → Rat}

theorem pairTransition (g : LightGuard v e) (pe : 0 ≤ e) (top : 2*v.l < v.V)
    (ok : capOk v e 2 v.p2 = true) (lo : 0 ≤ w) (hi : w ≤ v.s)
    (pf : 0 < pairWidth v e v.s) (pF : 0 < pairFull v) (pd : 0 ≤ d)
    (b : 0 ≤ tollAt T N (specialAt S d m)) (c : 0 ≤ tollAt T N (pairAt S))
    (first : scaledTerms T S m d (pairWidth v e v.s) N + 0 < d)
    (last : scaledTerms T S m d (pairFull v) N + remnant v e 2 v.p2 v.s < d) :
    scaledTerms T S m d (pairWidth v e w) N + remnant v e 2 v.p2 (v.s-w) < d := by
  obtain ⟨t,kt,kh,eq,mixW⟩ := pairSpan g pe lo hi
  apply interpolateScores pf pF pd kt kh mixW b c first last
  have h := residualChord g pe top ok (Rat.le_trans lo hi) kt kh eq
  simpa only [mix,Rat.mul_zero,Rat.zero_add] using h

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.pairPositive
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.pairTransition
