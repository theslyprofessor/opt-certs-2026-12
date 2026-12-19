/- Derived from BlockedLoads.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760BlockedRate
import LowTry1760BlockedKnot
import LowTry1760BlockedSlope

/-! Compare the short expressions with the caps actually used by the
    exact checker. For j=2 the full cap may also use the interior knot. -/
noncomputable section
open Classical Private617 FixGraph.Front.Replacement
namespace FixGraph.Front.Extension
set_option maxHeartbeats 4400000
set_option maxRecDepth 64000

variable {v : Row} {e j p b d m D Y h U : Rat}

def cutRate (v : Row) (e j p : Rat) :=
  let s := j*lower v e
  (1+(v.p-p)/(v.V-s))/
    (blockedTau j (lower v e) v.V v.Q v.a*(1-v.w-v.p0)*(1-s-p))

def shortRate (v : Row) (e j p : Rat) :=
  rateCoeff (j*lower v e) v.V p v.p /
    (blockedTau j (lower v e) v.V v.Q v.a*(1-v.V-v.p))

def atKnotRate (v : Row) (e j p b : Rat) :=
  let L := lower v e
  let K := min v.V (2*L+(b-L)*v.Q/v.a)
  v.a*rateCoeff (j*L) v.V p v.p*
    knotRatio (blockedTau j L v.V v.Q v.a) K v.V (j*L) (j*b) v.p

theorem shortDiscount : atKnotRate v e j p b ≤ capAt v e j p b := by
  let s := j*lower v e
  let K := min v.V (2*lower v e+(b-lower v e)*v.Q/v.a)
  let M := knotRatio (blockedTau j (lower v e) v.V v.Q v.a) K v.V s (j*b) v.p
  have eq : v.a*rateCoeff s v.V p v.p = v.a*(1+(v.p-p)/(v.V-s))/(1-s-p) := by
    unfold rateCoeff
    simp only [Rat.div_def]
    grind
  change v.a*rateCoeff s v.V p v.p*M ≤ _
  rw [eq]
  exact (maxBoth _ _).1

theorem shortRegular (nz : j*v.l ≠ 0) : cutRate v e j p ≤ (load v e j p).c := by
  dsimp only [load]
  rw [if_neg nz]
  exact (maxBoth _ _).1

theorem shortPer (nz : j ≠ 0) : shortRate v e j p ≤ (load v e j p).perA := by
  dsimp only [load]
  rw [if_neg nz]
  exact (maxBoth _ _).1

theorem shortMaximum (nz : j ≠ 0)
    (basic : U ≤ Y*(v.a*shortRate v e j p))
    (knot : U ≤ Y*atKnotRate v e j p v.l) (pn : 0 ≤ Y) :
    U ≤ Y*(load v e j p).cap := by
  dsimp only [load]
  rw [if_neg nz]
  apply Rat.le_trans _ (Rat.mul_le_mul_of_nonneg_left (maxBoth _ _).1 pn)
  split
  · rename_i w
    have eq := w.1
    subst j
    exact knot
  exact basic

private theorem addLoss {x y z u : Rat} (cap : max 0 (x-y) ≤ u)
    (up : u ≤ z) : x ≤ y+z := by
  have := Rat.le_trans (maxBoth 0 (x-y)).2 (Rat.le_trans cap up)
  grind

theorem combineShort (nz : j*v.l ≠ 0) (nj : j ≠ 0)
    (pn : 0 ≤ Y) (nd : 0 ≤ d) (nm : 0 ≤ m) (da : d ≤ v.a)
    (nb : 0 ≤ (load v e j p).base) (nn : 0 ≤ shortRate v e j p)
    (cost : let X := max 0 (h-blockedLoss v e j p d m D)
            X ≤ Y*(cutRate v e j p*(d+m)) ∧ X ≤ Y*(shortRate v e j p*d) ∧
            X ≤ Y*atKnotRate v e j p b ∧ X ≤ Y*atKnotRate v e j p v.l) :
    BlockedRate v e j p b d m D h Y := by
  let X := max 0 (h-blockedLoss v e j p d m D)
  obtain ⟨unit,per,disc,full⟩ := cost
  have lim : X ≤ Y*(v.a*shortRate v e j p) := by
    rw [Rat.mul_comm v.a]
    exact Rat.le_trans per (Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_left da nn) pn)
  have abs := shortMaximum nj lim full pn
  refine ⟨addLoss abs Rat.le_refl,addLoss unit ?_,addLoss per ?_,fun _ => addLoss disc ?_⟩
  · exact Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_right
      (shortRegular nz) (show 0 ≤ d+m by grind)) pn
  · apply Rat.mul_le_mul_of_nonneg_left _ pn
    have k := Rat.mul_le_mul_of_nonneg_right (shortPer (v:=v) (e:=e) (p:=p) nj) nd
    have z := Rat.mul_nonneg nb nm
    grind
  exact Rat.mul_le_mul_of_nonneg_left shortDiscount pn

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.combineShort
