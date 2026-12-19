/- Derived from BlockedTau.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760CapShort

/-! Uniform width from the cap on slope, also at the larger knot. -/
noncomputable section
open Classical Private617 FixGraph.Front.Replacement
namespace FixGraph.Front.Extension
set_option maxHeartbeats 4200000

variable {j L V Q A z b x y : Rat}

def blockedTau (j L V Q A : Rat) :=
  1-j*A/Q*(if j = 1 then (V-2*L)/(V-L) else 1)

theorem nonnegQuot (p : 0 ≤ x) (s : 0 < y) : 0 ≤ x/y := by
  apply canR s
  rw [Rat.div_mul_cancel (by grind),Rat.zero_mul]
  exact p

theorem blockedTauPos (caseJ : j=1 ∨ j=2)
    (pl : 0 < L) (pv : 2*L < V) (pa : 0 < A) (low : 2*A < Q) :
    0 < blockedTau j L V Q A := by
  have pq : 0 < Q := by grind
  have q : j*A/Q*Q = j*A := Rat.div_mul_cancel (by grind)
  have tj : j*A/Q < 1 := by
    apply (Rat.mul_lt_mul_right pq).mp
    rcases caseJ with rfl|rfl <;> grind
  have jp : 0 ≤ j*A/Q := nonnegQuot (Rat.mul_nonneg (by grind) (by grind)) pq
  have p : (V-2*L)/(V-L) ≤ 1 := (divRight (by grind)).mpr (by grind)
  have t := Rat.mul_le_mul_of_nonneg_left p jp
  unfold blockedTau
  split <;> grind

theorem blockedTauWidth (caseJ : j=1 ∨ j=2)
    (pl : 0 < L) (pv : 2*L < V) (pa : 0 < A) (pq : 0 < Q)
    (zl : j*L ≤ z) (zv : z ≤ V)
    (cond : Q*(b-L) ≤ A*max 0 (z-2*L)) :
    blockedTau j L V Q A*(z-j*L) ≤ z-j*b := by
  have mp : 0 ≤ j := by grind
  have eq : j*A/Q*Q = j*A := Rat.div_mul_cancel (by grind)
  let f := if j = 1 then (V-2*L)/(V-L) else 1
  have limit : max 0 (z-2*L) ≤ f*(z-j*L) := by
    unfold f
    by_cases h : j=1
    · rw [if_pos h,h]
      rw [h] at zl
      have pp : 0 < V-L := by grind
      have r := nonnegQuot (show 0 ≤ V-2*L by grind) pp
      have base := Rat.mul_nonneg r (show 0 ≤ z-1*L by grind)
      have ratio : (V-2*L)/(V-L)*(V-L)=V-2*L := Rat.div_mul_cancel (by grind)
      have s := Rat.mul_le_mul_of_nonneg_right zv (Rat.le_of_lt pl)
      have aux := congrArg (fun w => w*(z-L)) ratio
      change (if 0 ≤ z-2*L then z-2*L else 0) ≤ _
      split
      · apply canR pp
        grind
      exact base
    rw [if_neg h]
    change (if 0 ≤ z-2*L then z-2*L else 0) ≤ _
    have : j=2 := by grind
    rw [this] at zl ⊢
    split <;> grind
  have c := Rat.mul_le_mul_of_nonneg_left cond mp
  have r := Rat.mul_le_mul_of_nonneg_left limit (Rat.mul_nonneg mp (Rat.le_of_lt pa))
  have eq' := congrArg (fun w => w*(f*(z-j*L))) eq
  change (1-j*A/Q*f)*(z-j*L) ≤ z-j*b
  apply canR pq
  grind

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.blockedTauWidth
