/- Derived from ResidualBill.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760ResidualGuards
import LowTry1760ResidualWeighted
import LowTry1760LightOffers

/-! Direct connection to Private617.remnant, including the two
    discounted endpoints and the separate rounding allowance. -/
noncomputable section
open Classical Private617 FixGraph.Front.Inversion FixGraph.Front.Replacement
namespace FixGraph.Front.Extension
set_option maxHeartbeats 5200000

variable {v : Row} {e l j p z M x F : Rat}

def activeFloor (v : Row) (e : Rat) :=
  min (v.l-(v.q/2+extraL v+e)-e) (lower v e-v.Q/2-extraL v-2*e)+e

def upperFull (v : Row) (e j p z : Rat) :=
  (load v e j p).cap * max 0 (z-v.l+(v.q/2+extraL v+e))

def upperDisc (v : Row) (e j p z l : Rat) :=
  capAt v e j p l * max 0 (z-l+v.Q/2+extraL v+e)

def lightPrice (v : Row) (e j p z : Rat) :=
  let full := upperFull v e j p z*(1-v.q/(2*(z+v.a+extraL v)))
  let disc := if lower v e < v.l then
      max (upperDisc v e j p z (lower v e)) (upperDisc v e j p z (highDiscount v e)) *
        (1-v.Q/(2*(z+extraL v))) else 0
  max 0 (max full disc)

theorem remnantEq (v : Row) (e j p z : Rat) :
    remnant v e j p z = lightPrice v e j p z + (load v e j p).cap*e*z/activeFloor v e := by
  rfl

theorem lightPriceNN (v : Row) (e j p z : Rat) : 0 ≤ lightPrice v e j p z :=
  (maxBoth _ _).1

theorem floorRange (g : LightGuard v e) (pe : 0 ≤ e) (low : lower v e ≤ l) :
    0 < activeFloor v e ∧ activeFloor v e ≤ lightBase v e l ∧
    0 < lightDenom v e l := by
  have a := g.pa
  have d := g.nonneg
  have f := g.pFull
  have s := g.pDisc
  let u := v.l-(v.q/2+extraL v+e)-e
  let w := lower v e-v.Q/2-extraL v-2*e
  have h : 0 < min u w := by
    change 0 < if u ≤ w then u else w
    unfold u w
    split <;> grind
  obtain ⟨cu,cw⟩ := minCaps u w
  rw [activeFloor,lightBase,lightQuota,lightDenom]
  unfold u w at *
  split <;> grind

theorem basicBill (g : LightGuard v e) (pe : 0 ≤ e)
    (pm : 0 ≤ M) (limit : M ≤ (load v e j p).cap)
    (px : 0 ≤ x) (fz : F ≤ z)
    (rule : rebated (lightQuota v v.l) (lightDenom v e v.l) x (F-lightBase v e v.l)) :
    z*(M*x) ≤ F*lightPrice v e j p z := by
  obtain ⟨pt,lt,pb⟩ := floorRange g pe g.high
  have lx := rule.1
  have floor : lightBase v e v.l ≤ F := by grind
  have enough : M*(z-lightBase v e v.l) ≤ upperFull v e j p z := by
    have e1 := Rat.mul_le_mul_of_nonneg_right limit
      (show 0 ≤ z-lightBase v e v.l by grind)
    have e2 := Rat.mul_le_mul_of_nonneg_left
      (maxBoth 0 (z-v.l+(v.q/2+extraL v+e))).2 (Rat.le_trans pm limit)
    apply Rat.le_trans e1
    rw [show z-lightBase v e v.l=z-v.l+(v.q/2+extraL v+e) by
      rw [lightBase,lightQuota,if_pos rfl]; grind]
    exact e2
  refine weightedRebate pm px floor (by grind) fz pb rule (lightPriceNN _ _ _ _ _) enough ?_
  rw [show z-lightBase v e v.l+lightDenom v e v.l=z+v.a+extraL v by
    rw [lightBase,lightQuota,lightDenom,if_pos rfl,if_pos rfl]; grind,
    lightQuota,if_pos rfl]
  exact Rat.le_trans (maxBoth _ _).1 (maxBoth _ _).2

theorem discBill (g : LightGuard v e) (pe : 0 ≤ e)
    (sm : l < v.l) (low : lower v e ≤ l) (high : l ≤ highDiscount v e)
    (control : Controlled (lower v e) (highDiscount v e) (capAt v e j p))
    (cap : 0 < capAt v e j p (lower v e)) (pm : 0 ≤ M) (limit : M ≤ capAt v e j p l)
    (px : 0 ≤ x) (fz : F ≤ z)
    (rule : rebated (lightQuota v l) (lightDenom v e l) x (F-lightBase v e l)) :
    z*(M*x) ≤ F*lightPrice v e j p z := by
  obtain ⟨pt,lt,pb⟩ := floorRange g pe low
  have lx := rule.1
  have floor : lightBase v e l ≤ F := by grind
  have ne : l ≠ v.l := by grind
  have active : lower v e < v.l := by grind
  let K := max (upperDisc v e j p z (lower v e)) (upperDisc v e j p z (highDiscount v e))
  have enough : M*(z-lightBase v e l) ≤ K := by
    let w := z+v.Q/2+extraL v+e
    have h := control.bound low high w (Rat.le_of_lt cap)
    have eq (y : Rat) : w-y=z-y+v.Q/2+extraL v+e := by unfold w; grind
    rw [eq (lower v e),eq (highDiscount v e)] at h
    have first := Rat.mul_le_mul_of_nonneg_right limit
      (show 0 ≤ z-lightBase v e l by grind)
    have b := Rat.mul_le_mul_of_nonneg_left (maxBoth 0 (w-l)).2 (Rat.le_trans pm limit)
    rw [show w-l=z-lightBase v e l by
      unfold w; rw [lightBase,lightQuota,if_neg ne]; grind] at b
    rw [show w-l=z-lightBase v e l by
      unfold w; rw [lightBase,lightQuota,if_neg ne]; grind] at h
    exact Rat.le_trans first (Rat.le_trans b h)
  refine weightedRebate pm px floor (by grind) fz pb rule (lightPriceNN _ _ _ _ _) enough ?_
  rw [show z-lightBase v e l+lightDenom v e l=z+extraL v by
    rw [lightBase,lightQuota,lightDenom,if_neg ne,if_neg ne]; grind,
    lightQuota,if_neg ne,lightPrice,if_pos active]
  exact Rat.le_trans (maxBoth _ _).2 (maxBoth _ _).2

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.basicBill
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.discBill
