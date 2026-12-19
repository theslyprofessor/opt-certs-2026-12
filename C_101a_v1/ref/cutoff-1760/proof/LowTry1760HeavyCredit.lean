/- Derived from HeavyCredit.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760Issue

/-! Normalizations for a heavy part and its residual contact price. -/
noncomputable section
open Classical FixGraph.Front.Inversion FixGraph.Front.Replacement
namespace FixGraph.Front.Extension
set_option maxHeartbeats 3500000

variable {V : Type} [Space V] {G : Graph V} {P B : V → Prop}
variable {r : Int} {ρ σ e z R γ : Rat} {f : V → Rat}

theorem slackNN (frame : Frame G P r) (pρ : 0 ≤ ρ) (unit : (r:Rat)*ρ=1) (B : V → Prop) :
    0 ≤ slack2 G B ρ := by
  have h := Rat.intCast_le_intCast.mpr (debtLow frame B)
  simp only [Rat.intCast_mul,Rat.intCast_sub,Rat.intCast_ofNat] at h
  have u := Rat.mul_le_mul_of_nonneg_right h (Rat.mul_nonneg pρ pρ)
  have one := congrArg (fun w => 2*(w-ρ)*((size B:Rat)*ρ-w)) unit
  unfold slack2
  grind

theorem heavyIssue (frame : Frame G P r) (pρ : 0 ≤ ρ) (unit : (r:Rat)*ρ=1)
    (ep : ρ ≤ e) (low : e < 2*σ) (high : 2*σ-e < 1-ρ)
    (sizeB : (size B:Rat)*ρ = 1+z)
    (reserve : slack2 G B ρ = 2*R)
    (eq : γ=z+R/(2*σ-e)+e/2) :
    0 ≤ R ∧ e/2 ≤ γ ∧ 0 ≤ 2*(γ-z)-ρ ∧
      ∃ f : V → Rat, Earned G B B ρ (σ+γ) σ (2*(γ-z)-ρ) (σ-e/2) f := by
  have nonnegR := slackNN frame pρ unit B
  have pr : 0 ≤ R := by grind
  have u : R/(2*σ-e)*(2*σ-e)=R := Rat.div_mul_cancel (by grind)
  have pp : 0 < 2*σ-e := by grind
  have ne : 0 ≤ R/(2*σ-e) := Rat.le_of_mul_le_mul_right (by grind) pp
  have t : 0 ≤ debt G B := by
    rw [debtSum]
    exact nonneg fun _ => Int.mul_nonneg (nn _) (sz _)
  have r0 := Rat.mul_nonneg (Rat.intCast_nonneg.mpr t) (Rat.mul_nonneg pρ pρ)
  have q : e/2 ≤ γ := by
    by_cases h : 0 ≤ z
    · grind
    have c := Rat.mul_nonneg (show 0 ≤ -z by grind) (show 0 ≤ (1-ρ)-(2*σ-e) by grind)
    unfold slack2 at reserve
    rw [sizeB] at reserve
    apply Rat.le_of_mul_le_mul_right _ pp
    rw [eq]
    grind
  have pn : 0 ≤ 2*(γ-z)-ρ := by grind
  refine ⟨pr,q,pn,issue frame pρ unit (D:=B) (d:=σ-e/2)
    (fun _ p => p) (fun _ p => p) (by grind) Rat.le_refl pn (by grind)
    ?_ (by grind) (by grind)⟩
  have d := Rat.mul_nonneg (show 0 ≤ e-ρ by grind) (Rat.le_of_lt pp)
  rw [eq]
  grind

/-- The only nonlinear use of heavy credit. It needs the local
    upper inequality in rebated, with equality unnecessary. -/
theorem residualHeavy {F c : Rat} (ep : ρ ≤ e) (low : e < 2*σ)
    (eq : γ=z+R/(2*σ-e)+e/2) (start : σ ≤ F)
    (rule : rebated (2*(γ-z)-ρ) (σ-e/2) (c-(σ+γ)) (F-σ)) :
    c ≤ F + z + e/2 + R/(2*F-e) := by
  have u : R/(2*σ-e)*(2*σ-e)=R := Rat.div_mul_cancel (by grind)
  have v : R/(2*F-e)*(2*F-e)=R := Rat.div_mul_cancel (by grind)
  have a := Rat.mul_nonneg (show 0 ≤ F-σ by grind) (show 0 ≤ e-ρ by grind)
  have h := rule.2
  rw [eq] at h
  apply Rat.le_of_mul_le_mul_right _ (show 0 < 2*F-e by grind)
  grind

theorem heavyContact (ep : ρ ≤ e) (low : e < 2*σ)
    (eq : γ=z+R/(2*σ-e)+e/2)
    (a : Earned G B B ρ (σ+γ) σ (2*(γ-z)-ρ) (σ-e/2) f)
    {v : V} (h : visits G B B ρ (σ+γ) v) :
    σ ≤ f v ∧ touches G B ρ v ≤ f v+z+e/2+R/(2*f v-e) :=
  ⟨(a.floor h).1,residualHeavy ep low eq (a.floor h).1 (a.bonus v h)⟩

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.heavyIssue
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.heavyContact
