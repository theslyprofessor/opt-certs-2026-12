/- Derived from ResidualWeighted.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import Bonus
import LowTry1760CapBasics

/-! The weighted residual is charged only to ordinary active contacts.
    The total credit budget z can include slack. -/
noncomputable section
open Classical FixGraph.Front.Replacement
namespace FixGraph.Front.Extension
set_option maxHeartbeats 3900000

variable {M x F n b t z K L : Rat}

/-- The enlarged slope is only used when x>0. In particular a
    negative unreduced slope at zero excess causes no problem. -/
theorem weightedRebate (pm : 0 ≤ M) (px : 0 ≤ x) (pf : t ≤ F) (pt : 0 < t)
    (fz : F ≤ z) (pb : 0 < b) (rule : rebated n b x (F-t))
    (pl : 0 ≤ L) (h : M*(z-t) ≤ K) (cap : K*(1-n/(2*(z-t+b))) ≤ L) :
    z*(M*x) ≤ F*L := by
  have f : 0 < F := by grind
  have pz : 0 < z := by grind
  by_cases zero : x=0
  · have a := Rat.mul_nonneg (Rat.le_of_lt f) pl
    rw [zero]
    grind
  have pos : 0 < x := by grind
  have py : 0 < F-t := by have := rule.1; grind
  have d : 0 < 2*(z-t+b) := by grind
  let S := 1-n/(2*(z-t+b))
  have q : n/(2*(z-t+b))*(2*(z-t+b)) = n := Rat.div_mul_cancel (by grind)
  have e := congrArg (fun r => (F-t)*r) q
  have u := Rat.mul_nonneg (show 0 ≤ z-F by grind) (show 0 ≤ F-t-x by have := rule.1; grind)
  have y : x ≤ (F-t)*S := by
    have a := rule.2
    apply Rat.le_of_mul_le_mul_right _ d
    unfold S
    grind
  have ps : 0 ≤ S := by
    apply Rat.le_of_mul_le_mul_left _ py
    grind
  have a := Rat.mul_le_mul_of_nonneg_left y (Rat.mul_nonneg (Rat.le_of_lt pz) pm)
  have c := Rat.mul_le_mul_of_nonneg_right
    (Rat.mul_nonneg (show 0 ≤ z-F by grind) (Rat.le_of_lt pt)) (Rat.mul_nonneg pm ps)
  have i := Rat.mul_le_mul_of_nonneg_right h (Rat.mul_nonneg (Rat.le_of_lt f) ps)
  have k := Rat.mul_le_mul_of_nonneg_left (show K*S ≤ L from cap) (Rat.le_of_lt f)
  grind

variable {V : Type} [Space V] {A : V → Prop} {f g : V → Rat} {a T : Rat}

/-- g includes both the weighted excess and the blocking rounding loss.
    The rounding budget a is the common service cap times ε. -/
theorem aggregateResidual (pt : 0 < T) (pa : 0 ≤ a) (pl : 0 ≤ L) (pz : 0 ≤ z)
    (floor : ∀ v, A v → T ≤ f v) (limit : rows A f ≤ z)
    (individual : ∀ v, A v → z*(g v-a) ≤ f v*L) :
    rows A g ≤ L+a*z/T := by
  have cnt := Rat.intCast_nonneg.mpr (sz A)
  have low := qMono floor
  rw [qConst] at low
  have h : (size A:Rat) = 0 ∨ 0 < (size A:Rat) := by grind
  rcases h with none|some
  · have no (v : V) (p : A v) : False := by
      have z : 1 ≤ size A := by
        rw [←sing v]
        apply sizeMono (P:=fun w => w=v)
        rintro w rfl
        exact p
      have b := Rat.intCast_le_intCast.mpr z
      rw [Rat.intCast_ofNat] at b
      grind
    have eq : rows A g = rows A (fun _ => 0) := qEq fun v p => False.elim (no v p)
    have k : a*z/T*T=a*z := Rat.div_mul_cancel (by grind)
    have w := Rat.mul_nonneg pa pz
    have nn : 0 ≤ a*z/T := Rat.le_of_mul_le_mul_right (by grind) pt
    rw [eq,qConst]
    grind
  have pos := Rat.mul_pos some pt
  have zz : 0 < z := by grind
  have h := qMono individual
  rw [qMul,qSub,qConst,qRight] at h
  have u := Rat.mul_le_mul_of_nonneg_right limit pl
  have s : rows A g-(size A:Rat)*a ≤ L := Rat.le_of_mul_le_mul_left (by grind) zz
  have p := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans low limit) pa
  have eq : a*z/T*T=a*z := Rat.div_mul_cancel (by grind)
  have round : (size A:Rat)*a ≤ a*z/T := Rat.le_of_mul_le_mul_right (by grind) pt
  grind

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.weightedRebate
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.aggregateResidual
