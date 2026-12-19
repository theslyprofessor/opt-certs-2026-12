/- Derived from RankCalibrate.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Adapted imports and estimates for the three-row argument in the 1,760 proof. -/
import LowNewRoute

/-! The numerical thresholds are normalized by r-1 whereas Route.gain is
    the raw sum over the two endpoints. The factor two is explicit. -/
noncomputable section
open Classical FixGraph FixGraph.Front FixGraph.Front.Route
namespace Private617.Rank
set_option maxHeartbeats 3600000
variable {V : Type} [Space V]
variable {G : Graph V} {P : V → Prop} {r : Int}

def deficit (G : Graph V) (P : V → Prop) (r : Int) (e : Rat) (j : V) :=
  e*((r-size (sole G P j):Int):Rat)

def rawThreshold (t : V → V → Rat) (e : Rat) (i j : V) := 2*t i j/e

omit [Space V] in
theorem thresholdScaled (t : V → V → Rat) {e : Rat} (pe : 0 < e) (i j : V) :
    e*rawThreshold t e i j = 2*t i j := by
  rw [Rat.mul_comm,rawThreshold,Rat.div_mul_cancel (show e ≠ 0 by grind)]

theorem topScaled (G : Graph V) (P : V → Prop) {r : Int} {e : Rat}
    (unit : e*((r-1:Int):Rat)=1) (j : V) :
    e*(top G P r j:Rat) = 1+deficit G P r e j-e := by
  unfold top deficit
  simp only [Rat.intCast_sub,Rat.intCast_mul,Rat.intCast_ofNat] at unit ⊢
  grind

theorem slackScaled (G : Graph V) (P : V → Prop) {r : Int} {e : Rat}
    (unit : e*((r-1:Int):Rat)=1) (j k : V) :
    e*e*(slack G P r j k:Rat) =
      e+(deficit G P r e j-e)*(deficit G P r e k-e) := by
  have h := congrArg (fun t => e*t) unit
  unfold slack deficit
  simp only [Rat.intCast_add,Rat.intCast_sub,Rat.intCast_mul,Rat.intCast_ofNat] at h ⊢
  grind

theorem calibratedGates (F : Frame G P r) {e E ε : Rat}
    (unit : e*((r-1:Int):Rat)=1) (pe : 0 < e) (ce : e ≤ E) (ce₂ : e+e*e ≤ ε)
    (t : V → V → Rat)
    (cap : ∀ i, P i → ∀ j, P j → j ≠ i → 2*t i j ≤ 1+deficit G P r e j-E)
    (pairs : ∀ i, P i → ∀ j, P j → j ≠ i → ∀ k, P k → k ≠ i → j ≠ k →
       deficit G P r e j*deficit G P r e k+ε ≤
         (1+deficit G P r e j-E-2*t i j)*(1+deficit G P r e k-E-2*t i k)) :
    Gates G P r (rawThreshold t e) := by
  have nn (j : V) (pj : P j) : 0 ≤ deficit G P r e j :=
    Rat.mul_nonneg (Rat.le_of_lt pe)
      (Rat.intCast_nonneg.mpr (Int.sub_nonneg_of_le (F.limit j pj)))
  have lower (i : V) (pi : P i) (j : V) (pj : P j) (ji : j ≠ i) :
      0 ≤ 1+deficit G P r e j-E-2*t i j ∧
      1+deficit G P r e j-E-2*t i j ≤ e*((top G P r j:Rat)-rawThreshold t e i j) := by
    have a := topScaled G P unit j
    have b := thresholdScaled t pe i j
    have c := cap i pi j pj ji
    grind
  constructor
  · intro i pi j pj ji
    apply Rat.le_of_mul_le_mul_left _ pe
    have := lower i pi j pj ji
    grind
  intro i pi j pj ji k pk ki jk
  have j₀ := lower i pi j pj ji
  have k₀ := lower i pi k pk ki
  have hj := Rat.mul_le_mul_of_nonneg_right j₀.2 k₀.1
  have hk := Rat.mul_le_mul_of_nonneg_left k₀.2 (Rat.le_trans j₀.1 j₀.2)
  have zj := Rat.mul_nonneg (Rat.le_of_lt pe) (nn j pj)
  have zk := Rat.mul_nonneg (Rat.le_of_lt pe) (nn k pk)
  have both := pairs i pi j pj ji k pk ki jk
  apply Rat.le_of_mul_le_mul_left _ (Rat.mul_pos pe pe)
  rw [slackScaled G P unit j k]
  grind

end Private617.Rank
#print axioms Private617.Rank.calibratedGates
