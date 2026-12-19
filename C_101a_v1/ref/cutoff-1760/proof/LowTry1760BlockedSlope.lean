/- Derived from BlockedSlope.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760BlockedTau

/-! Subtract the intercept at s before applying slope estimates.
    This keeps the actual charge D on both sides of the short cut. -/
noncomputable section
open Classical Private617 FixGraph.Front.Replacement
namespace FixGraph.Front.Extension
set_option maxHeartbeats 4500000
set_option maxRecDepth 60000

variable {s V p q A d h D z m e o : Rat}

def rateCoeff (s V p q : Rat) := (1+(q-p)/(V-s))/(1-s-p)

theorem rateCoeffNN (pv : s < V) (pq : p ≤ q) (room : V+q < 1) :
    0 ≤ rateCoeff s V p q := by
  have := nonnegQuot (show 0 ≤ q-p by grind) (show 0 < V-s by grind)
  exact nonnegQuot (by grind) (by grind)

theorem interceptBound (ht : h ≤ m)
    (pv : s < V) (pq : p ≤ q) (room : V+q < 1)
    (pe : e ≤ p) (endLo : A < 2*(p-e)*(1-s-p))
    (endHi : A < 2*(q-e)*(1-V-q))
    (oz : o = (s+p)/(1-s-p)) (zv : z ≤ V)
    (M : 0 ≤ h+d+D) (pd : 0 ≤ d)
    (pay : ∀ u : Rat, 0 < 1-z-u → A < 2*(u-e)*(1-z-u) → (h+d+D)*(1-z-u) ≤ d) :
    let X := max 0 (h-min m (d*o-D))
    let K := rateCoeff s V p q
    X ≤ K*max 0 (z-s)*(h+d+D) ∧ X*(1-z-q) ≤ K*max 0 (z-s)*d := by
  intro X K
  have co : 0 ≤ K := rateCoeffNN pv pq room
  have off : o*(1-s-p)=s+p := by rw [oz,Rat.div_mul_cancel (by grind)]
  have offD := congrArg (fun w => d*w) off
  have pT : 0 < 1-s-p := by grind
  have nn := Rat.mul_nonneg co (maxBoth 0 (z-s)).1
  by_cases ok : h ≤ d*o-D
  · have small := leMinCaps ht ok
    have eq : X=0 := by
      change (if 0 ≤ h-min m (d*o-D) then h-min m (d*o-D) else 0) = 0
      split <;> grind
    rw [eq,Rat.zero_mul]
    exact ⟨Rat.mul_nonneg nn M,Rat.mul_nonneg nn pd⟩
  have eq : X=h-d*o+D := by
    have l : min m (d*o-D)=d*o-D := by
      change (if m ≤ d*o-D then m else d*o-D) = _
      split <;> grind
    unfold X
    rw [l]
    change (if 0 ≤ h-(d*o-D) then h-(d*o-D) else 0) = _
    split <;> grind
  have pos := Rat.mul_pos (show 0 < X by grind) pT
  rw [eq] at pos
  have sz : s < z := by
    apply Classical.byContradiction
    intro hsz
    have t := Rat.mul_nonneg (show 0 ≤ p-e by grind) (show 0 ≤ s-z by grind)
    have tax := pay p (by grind) (by grind)
    have y := Rat.mul_nonneg M (show 0 ≤ s-z by grind)
    grind
  obtain ⟨t,t0,t1,tz⟩ := qInterp pv (Rat.le_of_lt sz) zv
  let u := mix t p q
  have small : u ≤ q := by
    have e1 := blendLe t0 t1 pq (Rat.le_refl (a:=q))
    unfold u mix
    unfold mix at e1
    grind
  have test := sparseChord endLo endHi pq (Rat.le_of_lt pv) t0 t1
  rw [tz] at test
  have tax := pay u (by grind) test
  have gap : K*(z-s)*(1-s-p)=z+u-(s+p) := by
    have slope : (q-p)/(V-s)*(V-s)=q-p := Rat.div_mul_cancel (by grind)
    have coeff : K*(1-s-p)=1+(q-p)/(V-s) := Rat.div_mul_cancel (by grind)
    have c := congrArg (fun w => w*(z-s)) coeff
    have y := congrArg (fun w => w*t) slope
    have x := congrArg (fun w => (q-p)/(V-s)*w) tz
    unfold u mix
    unfold mix at x tz
    grind
  have zp : max 0 (z-s)=z-s := by
    change (if 0 ≤ z-s then z-s else 0) = _
    split <;> grind
  rw [zp] at nn ⊢
  have first : X ≤ K*(z-s)*(h+d+D) := by
    have r := congrArg (fun w => w*(h+d+D)) gap
    apply canR pT
    rw [eq]
    grind
  have bound := Rat.mul_nonneg M (show 0 ≤ q-u by grind)
  have last : (h+d+D)*(1-z-q) ≤ d := by grind
  refine ⟨first,?_⟩
  have c := Rat.mul_le_mul_of_nonneg_right first (show 0 ≤ 1-z-q by grind)
  have y := Rat.mul_le_mul_of_nonneg_left last nn
  grind

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.interceptBound
