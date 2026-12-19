/- Derived from BlockedShort.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760BlockedLoads
import LowTry1760BlockedPrice
import LowTry1760BlockedEstimate

/-! Short blocked service under the exact tested row assumptions. -/
noncomputable section
open Classical Private617 FixGraph.Front.Inversion FixGraph.Front.Replacement
namespace FixGraph.Front.Extension
set_option maxHeartbeats 5800000
set_option maxRecDepth 64000

variable {v : Row} {e j p b d m D Y z h X : Rat}

theorem shortService (g : LightGuard v e)
    (cas : j=1 ∨ j=2) (pq : 2*v.a < v.Q)
    (top : 2*v.l < v.V) (vb : v.V < 1-(v.m+e)/2)
    (room : v.V+v.p < 1) (pp : p ≤ v.p)
    (low : lower v e ≤ b) (high : b ≤ v.l)
    (cap : v.Q*(b-lower v e) ≤ ramp v e z)
    (zv : z ≤ v.V) (yn : 0 ≤ Y) (yw : z-j*b ≤ Y)
    (nd : 0 ≤ d) (da : d ≤ v.a) (nh : 0 ≤ h) (hm : h ≤ m)
    (dD : 0 ≤ D) (paid : d+D ≤ d*factorL v)
    (first : X ≤ rateCoeff (j*lower v e) v.V p v.p*max 0 (z-j*lower v e)*(h+d+D))
    (second : X*(1-z-v.p) ≤ rateCoeff (j*lower v e) v.V p v.p*max 0 (z-j*lower v e)*d)
    (excess : X=max 0 (h-blockedLoss v e j p d m D)) :
    BlockedRate v e j p b d m D h Y := by
  let L := lower v e
  let t := blockedTau j L v.V v.Q v.a
  let K := rateCoeff (j*L) v.V p v.p
  have pa := g.pa
  have q := g.pQ
  have pl : 0 < L := by
    have w := g.pw
    have y : v.w < L := g.low
    grind
  have hl : L ≤ v.l := g.high
  have pj : 0 < j := by grind
  have jh := Rat.mul_le_mul_of_nonneg_left hl (Rat.le_of_lt pj)
  have jv : j*v.l < v.V := by rcases cas with rfl|rfl <;> grind
  have pv : 2*L < v.V := by grind
  have floor : j*L < v.V := by grind
  have pt : 0 < t := blockedTauPos cas pl pv pa pq
  have pk : 0 ≤ K := rateCoeffNN floor pp room
  have px : 0 ≤ X := by rw [excess]; exact (maxBoth _ _).1
  have gap : 0 < 1-v.V-v.p := by grind
  have scale : 0 ≤ shortRate v e j p := nonnegQuot pk (Rat.mul_pos pt gap)
  have base : 0 ≤ (load v e j p).base := by
    change 0 ≤ 1/(1-(v.m+e)/2-j*v.l)
    exact nonnegQuot (by grind) (by grind)
  have width : t*max 0 (z-j*L) ≤ Y := by
    change t*(if 0 ≤ z-j*L then z-j*L else 0) ≤ Y
    split
    · exact Rat.le_trans (blockedTauWidth cas pl pv pa q (by grind) zv cap) yw
    rw [Rat.mul_zero]
    exact yn
  have line : (d+D)*(1-v.w-v.p0) ≤ d := by
    have k := Rat.mul_le_mul_of_nonneg_right paid (Rat.le_of_lt g.scale)
    rw [Rat.mul_assoc d,g.factor,Rat.mul_one] at k
    exact k
  have ends (β : Rat) (bb : b ≤ β) (upper : β ≤ v.l) :
      X ≤ Y*atKnotRate v e j p β := by
    have t1 := Rat.mul_le_mul_of_nonneg_left bb (Rat.le_of_lt pj)
    have t2 := Rat.mul_le_mul_of_nonneg_left upper (Rat.le_of_lt pj)
    obtain ⟨pm,w⟩ := actualKnot cas pl pv pa pq zv gap (Rat.le_trans low bb)
      (by grind) yn width (by grind)
    exact actualSlope zv gap w pk nd da pm yn second
  refine combineShort (by have := Rat.mul_pos pj (show 0 < v.l by grind); grind)
    (by grind) yn nd (by grind) da base scale ?_
  dsimp only
  rw [←excess]
  exact ⟨unitSlope yn pt g.scale (Rat.le_of_lt g.upper) (by grind) nh hm (by grind)
    line width pk first, perSlope zv pt gap width pk nd px second,
    ends b Rat.le_refl high, ends v.l high Rat.le_refl⟩

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.shortService
