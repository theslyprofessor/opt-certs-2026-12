/- Derived from BlockedEstimate.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760BlockedKnot
import LowTry1760BlockedSlope

/-! Three estimates on the same excess X. All denominators are
    canceled strictly positively, even if h or d vanishes. -/
noncomputable section
open Classical Private617 FixGraph.Front.Replacement
namespace FixGraph.Front.Extension
set_option maxHeartbeats 5000000
set_option maxRecDepth 60000

variable {s V p q A d h D z m Y X t W U K x M : Rat}

theorem unitSlope (pn : 0 ≤ Y) (pt : 0 < t) (pw : 0 < W) (wu : W ≤ 1)
    (ps : 0 < 1-s-p) (ph : 0 ≤ h) (hd : h ≤ m) (dd : 0 ≤ d+D)
    (paid : (d+D)*W ≤ d)
    (width : t*x ≤ Y) (pc : 0 ≤ rateCoeff s V p q)
    (cost : X ≤ rateCoeff s V p q*x*(h+d+D)) :
    X ≤ Y*((1+(q-p)/(V-s))/(t*W*(1-s-p))*(d+m)) := by
  let k := rateCoeff s V p q
  let u := (1+(q-p)/(V-s))/(t*W*(1-s-p))
  have fac : u*(t*W)=k := by
    have t0 := Rat.mul_pos (Rat.mul_pos pt pw) ps
    have z : u*(t*W*(1-s-p)) = 1+(q-p)/(V-s) := Rat.div_mul_cancel (by grind)
    have v : k*(1-s-p)=1+(q-p)/(V-s) := Rat.div_mul_cancel (by grind)
    have le : u*(t*W) ≤ k := canR ps (by grind)
    have ge : k ≤ u*(t*W) := canR ps (by grind)
    grind
  have low := Rat.mul_le_mul_of_nonneg_left wu ph
  have a := Rat.mul_le_mul_of_nonneg_right cost (Rat.le_of_lt (Rat.mul_pos pt pw))
  have b := Rat.mul_le_mul_of_nonneg_left width
    (Rat.mul_nonneg pc (Rat.mul_nonneg (Rat.le_of_lt pw) (show 0 ≤ h+d+D by grind)))
  have c := Rat.mul_le_mul_of_nonneg_left (show (h+d+D)*W ≤ d+m by grind)
    (Rat.mul_nonneg pc pn)
  have eq := congrArg (fun w => w*Y*(d+m)) fac
  change X ≤ Y*(u*(d+m))
  unfold k at eq
  apply canR (Rat.mul_pos pt pw)
  grind

theorem perSlope (pz : z ≤ V) (pt : 0 < t) (room : 0 < 1-V-q)
    (width : t*x ≤ Y) (pc : 0 ≤ K) (pd : 0 ≤ d) (px : 0 ≤ X)
    (cost : X*(1-z-q) ≤ K*x*d) :
    X ≤ Y*(K/(t*(1-V-q))*d) := by
  have prod := Rat.mul_pos pt room
  have fac : K/(t*(1-V-q))*(t*(1-V-q))=K := Rat.div_mul_cancel (by grind)
  have a := Rat.mul_nonneg px (show 0 ≤ V-z by grind)
  have b := Rat.mul_le_mul_of_nonneg_right (show X*(1-V-q) ≤ K*x*d by grind)
    (Rat.le_of_lt pt)
  have c := Rat.mul_le_mul_of_nonneg_left width (Rat.mul_nonneg pc pd)
  have eq := congrArg (fun w => w*Y*d) fac
  apply canR prod
  grind

theorem actualSlope (pz : z ≤ V) (room : 0 < 1-V-q)
    (width : x ≤ M*Y*(1-z-q)) (pc : 0 ≤ K) (pd : 0 ≤ d) (up : d ≤ A)
    (nn : 0 ≤ M) (pn : 0 ≤ Y) (cost : X*(1-z-q) ≤ K*x*d) :
    X ≤ Y*(A*K*M) := by
  have gap : 0 < 1-z-q := by grind
  have b := Rat.mul_le_mul_of_nonneg_left width (Rat.mul_nonneg pc pd)
  have c := Rat.mul_le_mul_of_nonneg_right up
    (Rat.mul_nonneg (Rat.mul_nonneg pc nn) (Rat.mul_nonneg pn (Rat.le_of_lt gap)))
  apply canR gap
  grind

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.unitSlope
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.perSlope
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.actualSlope
