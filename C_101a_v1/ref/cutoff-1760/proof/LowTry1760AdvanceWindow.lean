/- Derived from AdvanceWindow.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760FrameSetup
noncomputable section
open Classical Private617
namespace FixGraph.Front.Replacement
open FixGraph.Front.Inversion
set_option maxHeartbeats 4600000
set_option maxRecDepth 60000
variable {V : Type} [Space V]
variable {G : Graph V} {P T W : V → Prop} {C : V → V → Prop} {r K : Int}
variable {R e b : Rat}

theorem splitDebt (F : Frame G P r) (s : IsSplit W T C) (h : size T = K) :
    2*(r-1)*(size W-K*r) ≤ debtIn G T C ∧ 0 ≤ debtIn G T C := by
  constructor
  · have a := s (fun _ => 1)
    simp only [onConst, Int.mul_one] at a
    have m := onMono (P:=T) (f:=fun i => 2*(r-1)*(size (C i)-r))
      (g:=fun i => debt G (C i)) (fun i _ => debtLow F _)
    rw [onMul,onSub,onConst,h,←a] at m
    exact m
  apply nonneg
  intro y
  apply Int.mul_nonneg (nn _)
  change 0 ≤ debt G (C y)
  rw [debtSum]
  exact nonneg fun _ => Int.mul_nonneg (nn _) (sz _)

private theorem moveBound {D d r : Rat} (h : 2*(r-1)*d ≤ D) (nd : 0 ≤ D)
    (unit : r*R=1) (le : R ≤ e) (tiny : e < 1)
    (charge : D*R*R/2 ≤ b) : d*R ≤ b/(1-e) := by
  have pos : 0 < 1-e := by grind
  apply canR pos
  rw [Rat.div_mul_cancel (by grind)]
  have twice : D*R*R/2*2 = D*R*R := Rat.div_mul_cancel (by grind)
  by_cases ph : 0 ≤ d*R
  · have t := Rat.mul_le_mul_of_nonneg_right h (qSquare R)
    have v := Rat.mul_le_mul_of_nonneg_left le ph
    have c := congrArg (fun t => t*(d*R)) unit
    grind
  have q := Rat.mul_nonneg nd (qSquare R)
  have v := Rat.mul_nonneg (show 0 ≤ -(d*R) by grind) (Rat.le_of_lt pos)
  grind

theorem feedbackStep (F : Frame G P r) (s : IsSplit W T C) (h : size T = K)
    (unit : (r:Rat)*R=1) (le : R ≤ e) (tiny : e < 1)
    (charge : (debtIn G T C:Rat)*R*R/2 ≤ b) :
    ((size W-K*r:Int):Rat)*R ≤ b/(1-e) := by
  obtain ⟨q,t⟩ := splitDebt F s h
  have p := Rat.intCast_le_intCast.mpr q
  rw [Rat.intCast_mul,Rat.intCast_mul,Rat.intCast_ofNat,Rat.intCast_sub,Rat.intCast_ofNat] at p
  exact moveBound p (Rat.intCast_nonneg.mpr t) unit le tiny charge
end FixGraph.Front.Replacement
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.feedbackStep
