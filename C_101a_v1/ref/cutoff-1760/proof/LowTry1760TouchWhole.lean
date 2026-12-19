/- Derived from TouchWhole.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760TouchRate
noncomputable section
open Classical Private617
namespace FixGraph.Front.Inversion
open FixGraph.Front.Replacement
set_option maxHeartbeats 6800000
set_option maxRecDepth 60000

variable {a x eta R b e : Rat}
variable {V : Type} [Space V]
variable {G : Graph V} {A D W : V → Prop}
variable {k r : Int}

def touchOneCap (b x eta a e K : Rat) :=
  (b+max (sq x) (sq eta+2*eta*a)+e*K*(K+1))/2

def touchPairCap (b x eta a e K : Rat) :=
  (b+max (sq x) (sq eta+4*eta*a+2*sq a)+e*(K+1)*(K+2))/2

theorem touchOneRate (g : Tangents G r) (hk : 1 ≤ k) (hr : k+1 ≤ r)
    (cl : clique G A) (dis : ∀ x, A x → W x → False)
    (unit : (r:Rat)*R=1) (small : R ≤ e)
    (bound : (beta G W r k:Rat)*R*R ≤ b)
    (pg : 0 ≤ eta) (dg : -eta ≤ spreadBy W r k R) (dx : spreadBy W r k R ≤ x)
    (sa : 0 ≤ shortBy A r R ∧ shortBy A r R ≤ a) :
    touch G A W R ≤ touchOneCap b x eta a e (k:Rat) := by
  have c := Rat.intCast_le_intCast.mpr (touchWhole g hk hr cl dis)
  simp only [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_sub,Rat.intCast_ofNat] at c
  have w := Rat.mul_le_mul_of_nonneg_right c (qSquare R)
  have q := jointQuad pg dg dx sa (show (0:Rat) ≤ 0 ∧ (0:Rat) ≤ 0 by grind)
  rw [show eta*eta+2*eta*(a+0)+2*a*0=sq eta+2*eta*a by unfold sq; grind] at q
  simp only [spreadBy,shortBy,Rat.intCast_sub,Rat.intCast_mul] at q
  have z : 0 ≤ (k:Rat) := Rat.intCast_nonneg.mpr (by omega)
  have h := Rat.mul_le_mul_of_nonneg_right small
    (Rat.mul_nonneg z (show 0 ≤ (k:Rat)+1 by grind))
  have u := congrArg (fun v => v*R*(k:Rat)*((k:Rat)+1)) unit
  apply canR (show (0:Rat)<2 by grind)
  unfold touch touchOneCap
  rw [Rat.div_mul_cancel (by grind)]
  grind

theorem touchTwoRate (g : Tangents G r) (hk : 0 ≤ k) (hr : k+2 ≤ r)
    (cl : clique G A) (dis : ∀ x, A x → W x → False)
    (cl' : clique G D) (dis' : ∀ x, D x → W x → False)
    (ad : ∀ x, A x → D x → False)
    (unit : (r:Rat)*R=1) (small : R ≤ e)
    (bound : (beta G W r k:Rat)*R*R ≤ b)
    (pg : 0 ≤ eta) (dg : -eta ≤ spreadBy W r k R) (dx : spreadBy W r k R ≤ x)
    (sa : 0 ≤ shortBy A r R ∧ shortBy A r R ≤ a)
    (sd : 0 ≤ shortBy D r R ∧ shortBy D r R ≤ a) :
    touch G A W R + touch G D W R + touch G A D R ≤ touchPairCap b x eta a e (k:Rat) := by
  have c := Rat.intCast_le_intCast.mpr (touchTwo g hk hr cl dis cl' dis' ad)
  simp only [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_sub,Rat.intCast_ofNat] at c
  have w := Rat.mul_le_mul_of_nonneg_right c (qSquare R)
  have q := jointQuad pg dg dx sa sd
  rw [show eta*eta+2*eta*(a+a)+2*a*a=sq eta+4*eta*a+2*sq a by unfold sq; grind] at q
  simp only [spreadBy,shortBy,Rat.intCast_sub,Rat.intCast_mul] at q
  have z : 0 ≤ (k:Rat) := Rat.intCast_nonneg.mpr hk
  have h := Rat.mul_le_mul_of_nonneg_right small
    (Rat.mul_nonneg (show 0 ≤ (k:Rat)+1 by grind) (show 0 ≤ (k:Rat)+2 by grind))
  have u := congrArg (fun v => v*R*((k:Rat)+1)*((k:Rat)+2)) unit
  apply canR (show (0:Rat)<2 by grind)
  unfold touch touchPairCap
  rw [Rat.div_mul_cancel (by grind)]
  grind

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.touchOneRate
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.touchTwoRate
