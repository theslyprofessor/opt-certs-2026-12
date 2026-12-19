/- Derived from ResidualAt.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760ResidualRatio
import LowNewArithmetic

/-! Prove the particular service cap has the endpoint property on
    every actual discounted threshold. No differentiability assumptions. -/
noncomputable section
open Classical Private617 FixGraph.Front.Replacement
namespace FixGraph.Front.Extension
set_option maxHeartbeats 4500000

variable {L U j V p q a C t B X h m d : Rat}

private theorem controlSecond (pj : 0 ≤ j) (top : j*U < V) (room : 0 < 1-V-p) :
    Controlled L U (fun x => (V-j*L)/((V-j*x)*(1-V-p))) := by
  have ok (x : Rat) (_ : L ≤ x) (b : x ≤ U) :
      0 < V*(1-V-p)-j*(1-V-p)*x := by
    have u := Rat.mul_le_mul_of_nonneg_left b pj
    have z := Rat.mul_pos (show 0 < V-j*x by grind) room
    grind
  apply (ratioControl (V-j*L) ok).same
  intro x _ _
  rw [show V*(1-V-p)-j*(1-V-p)*x=(V-j*x)*(1-V-p) by grind]

private theorem controlFirst (pa : 0 < a) (pq : 0 ≤ q) (pt : 0 < t)
    (cut : (U-L)*q ≤ a*(V-2*L)) (room : 0 < 1-V-p) :
    Controlled L U (fun x => 1/(t*(1-min V (2*L+(x-L)*q/a)-p))) := by
  let A := t*(1-2*L+L*(q/a)-p)
  let D := t*(q/a)
  have knot (x : Rat) (hu : x ≤ U) : 2*L+(x-L)*q/a ≤ V := by
    have y := Rat.mul_nonneg (show 0 ≤ U-x by grind) pq
    have u : (x-L)*q/a*a = (x-L)*q := Rat.div_mul_cancel (by grind)
    exact Rat.le_of_mul_le_mul_right (by grind) pa
  have form (x : Rat) : A-D*x=t*(1-(2*L+(x-L)*q/a)-p) := by
    unfold A D
    simp only [Rat.div_def]
    grind
  have pos (x : Rat) (_ : L ≤ x) (u : x ≤ U) : 0 < A-D*x := by
    have := knot x u
    rw [form]
    exact Rat.mul_pos pt (by grind)
  apply (ratioControl 1 pos).same
  intro x _ u
  have eq : min V (2*L+(x-L)*q/a) = 2*L+(x-L)*q/a := by
    have := knot x u
    change (if V ≤ 2*L+(x-L)*q/a then V else 2*L+(x-L)*q/a) = _
    split <;> grind
  rw [eq,form]

private theorem controlLong (pj : 0 ≤ j) (top : j*U < V) (vb : V < B)
    (pa : 0 ≤ a) (pm : 0 ≤ m) (X h d : Rat) :
    let far := fun z x => max 0 (1-h*(B-z))/(z-j*x)
    let lg := fun x => if d ≤ V then m*far V x else max (a*far V x/(B-V)) (m*far d x)
    Controlled L U (fun x => if B-V<X ∧ V<d then
        max (m*far d x) (a*max 0 (1/X-h)/(V-j*x)) else lg x) := by
  intro far lg
  have pos (z : Rat) (g : V ≤ z) (x : Rat) (_ : L ≤ x) (u : x ≤ U) : 0 < z-j*x := by
    have := Rat.mul_le_mul_of_nonneg_left u pj
    grind
  have ok (z : Rat) (g : V ≤ z) : Controlled L U (far z) :=
    ratioControl _ (pos z g)
  by_cases c : B-V<X ∧ V<d
  · simp only [if_pos c]
    exact ((ok d (Rat.le_of_lt c.2)).scale pm).maximum
      (ratioControl _ (pos V Rat.le_refl))
  simp only [if_neg c,lg]
  by_cases hv : d ≤ V
  · simp only [if_pos hv]
    exact (ok V Rat.le_refl).scale pm
  simp only [if_neg hv]
  have nn : 0 ≤ a/(B-V) := by
    have e : a/(B-V)*(B-V)=a := Rat.div_mul_cancel (by grind)
    exact Rat.le_of_mul_le_mul_right (by grind) (show 0 < B-V by grind)
  refine Controlled.maximum ?_ ((ok d (by grind)).scale pm)
  apply ((ok V Rat.le_refl).scale nn).same
  intro x _ _
  simp only [Rat.div_def]
  grind

theorem controlCap {v : Row} {e : Rat} (lo : L=lower v e)
    (pa : 0 < v.a) (pm : 0 ≤ v.m) (pq : 0 ≤ v.Q)
    (pj : 0 ≤ j) (top : j*U < v.V) (cut : (U-L)*v.Q ≤ v.a*(v.V-2*L))
    (room : 0 < 1-v.V-v.p) (vb : v.V < 1-(v.m+e)/2)
    (pt : 0 < 1-j*v.a/v.Q*(if j=1 then (v.V-2*L)/(v.V-L) else 1))
    (pc : 0 ≤ v.a*(1+(v.p-p)/(v.V-j*L))/(1-j*L-p)) :
    Controlled L U (capAt v e j p) := by
  subst L
  have short := ((controlFirst pa pq pt cut room).maximum (controlSecond pj top room)).scale pc
  have base : Controlled (lower v e) U (fun x => v.m/(1-(v.m+e)/2-j*x)) := by
    apply ratioControl
    intro x _ u
    have := Rat.mul_le_mul_of_nonneg_left u pj
    grind
  exact short.maximum (base.maximum (controlLong pj top vb (Rat.le_of_lt pa) pm
    (1-v.V-v.p) ((j*lower v e+p)/(1-j*lower v e-p)+1-1/(1-v.w-v.p0))
    (1-(v.m+e)/2-v.a/v.m)))

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.controlCap
