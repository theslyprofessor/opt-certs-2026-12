/- Derived from BlockedKnot.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760BlockedTau

/-! Interpolate the two rates at the knot and V without dividing by
    z-s. The argument includes the coincident knot K=s. -/
noncomputable section
open Classical Private617 FixGraph.Front.Replacement
namespace FixGraph.Front.Extension
set_option maxHeartbeats 5100000
set_option maxRecDepth 64000

variable {t L V K Q A j b p s z c Y M : Rat}

def knotRatio (t K V s c p : Rat) :=
  max (1/(t*(1-K-p))) ((V-s)/((V-c)*(1-V-p)))

private theorem leftRate (pt : 0 < t) (pz : 0 < 1-z-p)
    (zk : z ≤ K) (pn : 0 ≤ Y)
    (pw : t*max 0 (z-s) ≤ Y) (pm : 0 ≤ M) (cap : 1 ≤ M*t*(1-K-p)) :
    max 0 (z-s) ≤ M*Y*(1-z-p) := by
  have a := Rat.mul_le_mul_of_nonneg_left cap (maxBoth 0 (z-s)).1
  have r := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg pm (Rat.le_of_lt pt))
    (maxBoth 0 (z-s)).1) (show 0 ≤ K-z by grind)
  have v := Rat.mul_le_mul_of_nonneg_left pw (Rat.mul_nonneg pm (Rat.le_of_lt pz))
  have n := Rat.mul_nonneg pm pn
  grind

theorem knotWidth (pt : 0 < t) (zv : z ≤ V)
    (room : 0 < 1-V-p) (gap : c < V)
    (sk : s ≤ K) (kv : K ≤ V)
    (kn : K < V → t*(K-s) ≤ K-c)
    (pn : 0 ≤ Y) (pw : t*max 0 (z-s) ≤ Y) (wc : z-c ≤ Y) :
    let M := knotRatio t K V s c p
    0 ≤ M ∧ max 0 (z-s) ≤ M*Y*(1-z-p) := by
  intro M
  have d := Rat.mul_pos pt (show 0 < 1-K-p by grind)
  have f := Rat.mul_pos (show 0 < V-c by grind) room
  have pm : 0 ≤ M := Rat.le_trans (nonnegQuot (show (0:Rat) ≤ 1 by grind) d) (maxBoth _ _).1
  have lo : 1 ≤ M*t*(1-K-p) := by
    rw [Rat.mul_assoc]
    exact (divRight d).mp (maxBoth _ _).1
  have hi : V-s ≤ M*(V-c)*(1-V-p) := by
    rw [Rat.mul_assoc]
    exact (divRight f).mp (maxBoth _ _).2
  refine ⟨pm,?_⟩
  by_cases l : z ≤ K
  · exact leftRate pt (by grind) l pn pw pm lo
  have kv' : K < V := by grind
  have endpoint : K-s ≤ M*(K-c)*(1-K-p) := by
    have x := Rat.mul_le_mul_of_nonneg_left lo (show 0 ≤ K-s by grind)
    have a := Rat.mul_le_mul_of_nonneg_left (kn kv')
      (Rat.mul_nonneg pm (show 0 ≤ 1-K-p by grind))
    grind
  obtain ⟨r,r0,r1,rz⟩ := qInterp kv' (show K ≤ z by grind) zv
  have mid := blendCap r0 r1 (show K-c ≤ V-c by grind)
    (show 1-V-p ≤ 1-K-p by grind) pm endpoint hi
  have m1 : mix r (K-s) (V-s)=z-s := by rw [←rz]; unfold mix; grind
  have m2 : mix r (K-c) (V-c)=z-c := by rw [←rz]; unfold mix; grind
  have m3 : mix r (1-K-p) (1-V-p)=1-z-p := by rw [←rz]; unfold mix; grind
  rw [m1,m2,m3] at mid
  have v := Rat.mul_le_mul_of_nonneg_left wc (Rat.mul_nonneg pm (show 0 ≤ 1-z-p by grind))
  change (if 0 ≤ z-s then z-s else 0) ≤ _
  split <;> grind

theorem actualKnot (caseJ : j=1 ∨ j=2)
    (pl : 0 < L) (pv : 2*L < V) (pa : 0 < A) (low : 2*A < Q)
    (zv : z ≤ V) (room : 0 < 1-V-p)
    (lb : L ≤ b) (gap : j*b < V)
    (pn : 0 ≤ Y) (pw : blockedTau j L V Q A*max 0 (z-j*L) ≤ Y)
    (wc : z-j*b ≤ Y) :
    let K := min V (2*L+(b-L)*Q/A)
    let M := knotRatio (blockedTau j L V Q A) K V (j*L) (j*b) p
    0 ≤ M ∧ max 0 (z-j*L) ≤ M*Y*(1-z-p) := by
  intro K M
  have pq : 0 < Q := by grind
  have top : K ≤ V := (minCaps _ _).1
  have add := nonnegQuot (Rat.mul_nonneg (show 0 ≤ b-L by grind) (Rat.le_of_lt pq)) pa
  have bottom : 2*L ≤ K := leMinCaps (by grind) (by grind)
  have start : j*L ≤ K := by rcases caseJ with rfl|rfl <;> grind
  refine knotWidth (blockedTauPos caseJ pl pv pa low) zv room gap start top ?_ pn pw wc
  intro sm
  have eq : K=2*L+(b-L)*Q/A := by
    change (if V ≤ 2*L+(b-L)*Q/A then V else 2*L+(b-L)*Q/A) < V at sm
    change (if V ≤ 2*L+(b-L)*Q/A then V else 2*L+(b-L)*Q/A) = _
    split <;> grind
  have ratio : (b-L)*Q/A*A = (b-L)*Q := Rat.div_mul_cancel (by grind)
  have u := congrArg (fun x => x*A) eq
  have v := Rat.mul_le_mul_of_nonneg_left (maxBoth 0 (K-2*L)).2 (Rat.le_of_lt pa)
  exact blockedTauWidth caseJ pl pv pa pq start top (by grind)

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.actualKnot
