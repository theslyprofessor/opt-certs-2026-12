/- Derived from TouchRate.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760TouchSet
import LowTry1760SpecialSquare
noncomputable section
open Classical Private617
namespace FixGraph.Front.Inversion
open FixGraph.Front.Replacement
set_option maxHeartbeats 5700000
set_option maxRecDepth 66000

variable {a b d x eta s t R U e : Rat}

private theorem oneDen (x : Rat) : x/1=x := by
  have k : x/1*1=x := Rat.div_mul_cancel (by grind)
  rw [Rat.mul_one] at k
  exact k

theorem jointQuad (pg : 0 ≤ eta) (dg : -eta ≤ d) (dx : d ≤ x)
    (sa : 0 ≤ s ∧ s ≤ a) (tb : 0 ≤ t ∧ t ≤ b) :
    d*d-2*(s+t)*d+2*s*t ≤ max (sq x) (eta*eta+2*eta*(a+b)+2*a*b) := by
  have r := specialQuad (v:=1) (u:=1) (l:=0) (land:=0)
    (by grind) (by grind) (by grind) dg dx pg (by grind) (by grind)
    sa.1 sa.2 tb.1 tb.2
  simp only [Rat.one_mul,oneDen,Rat.add_zero] at r
  rw [show sq (eta+a+b)-sq a-sq b=eta*eta+2*eta*(a+b)+2*a*b by unfold sq; grind] at r
  refine Rat.le_trans ?_ r
  unfold sq
  grind

variable {V J : Type} [Space V] [Space J]
variable {G : Graph V} {A D W : V → Prop} {P : J → Prop} {B : J → V → Prop}
variable {k r : Int}

def touch (G : Graph V) (A B : V → Prop) (R : Rat) :=
  (onS A (deg G B):Rat)*R*R

def shortBy (A : V → Prop) (r : Int) (R : Rat) := ((r-size A:Int):Rat)*R

def spreadBy (W : V → Prop) (r k : Int) (R : Rat) := ((size W-k*r:Int):Rat)*R

theorem touchNN (G : Graph V) (A B : V → Prop) (R : Rat) :
    0 ≤ touch G A B R := by
  have n : 0 ≤ onS A (deg G B) := nonneg fun x => Int.mul_nonneg (nn _) (dn _ _ _)
  unfold touch
  rw [Rat.mul_assoc]
  exact Rat.mul_nonneg (Rat.intCast_nonneg.mpr n) (qSquare _)

theorem touchLight (g : Tangents G r) (hr : 2 ≤ r)
    (cl : clique G A) (cl' : clique G D) (dis : ∀ x, A x → D x → False)
    (unit : (r:Rat)*R=1) (small : R ≤ e)
    (sa : 0 ≤ shortBy A r R ∧ shortBy A r R ≤ a)
    (sd : 0 ≤ shortBy D r R ∧ shortBy D r R ≤ a) :
    touch G A D R ≤ sq a+e := by
  have h := touchSet g hr cl dis
  rw [debt,cliqueVol cl',Int.sub_self] at h
  have c := Rat.intCast_le_intCast.mpr h
  simp only [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_ofNat] at c
  have h₁ := Rat.mul_le_mul_of_nonneg_right c (qSquare R)
  have h₂ := Rat.mul_le_mul_of_nonneg_right sa.2 sd.1
  have h₃ := Rat.mul_le_mul_of_nonneg_left sd.2 (Rat.le_trans sa.1 sa.2)
  have h₄ := congrArg (fun v => v*R) unit
  unfold shortBy at h₂ h₃
  rw [Rat.intCast_sub,Rat.intCast_sub] at h₂
  rw [Rat.intCast_sub] at h₃
  rw [Rat.intCast_sub,Rat.intCast_sub] at h₁
  unfold touch sq
  grind

/-- No positive excess correction needed for the slope 2 estimate. -/
theorem touchSplitRate (g : Tangents G r) (hr : 2 ≤ r)
    (cl : clique G A) (dis : ∀ x, A x → W x → False)
    (s : IsSplit W P B) (unit : (r:Rat)*R=1) (small : R ≤ e)
    (budget : (debtIn G P B:Rat)*R*R ≤ 2*U)
    (pg : 0 ≤ eta) (dg : -eta ≤ spreadBy W r (size P) R)
    (sa : 0 ≤ shortBy A r R ∧ shortBy A r R ≤ a) :
    touch G A W R ≤ U+e*(size P:Rat)+a*eta := by
  have c := Rat.intCast_le_intCast.mpr (touchSplit g hr cl dis s)
  simp only [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_ofNat,Rat.intCast_sub] at c
  have h₁ := Rat.mul_le_mul_of_nonneg_right c (qSquare R)
  have h₂ := Rat.mul_le_mul_of_nonneg_left dg sa.1
  have h₃ := Rat.mul_le_mul_of_nonneg_right sa.2 pg
  have h₄ := congrArg (fun v => v*R*(size P:Rat)) unit
  have h₅ := Rat.mul_le_mul_of_nonneg_right small (Rat.intCast_nonneg.mpr (sz P))
  simp only [spreadBy,shortBy,Rat.intCast_sub,Rat.intCast_mul] at h₂ h₃
  unfold touch
  grind

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.touchLight
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.touchSplitRate
