/- Derived from RateBill.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760RatePivot
import LowTry1760CopyBill
import LowTry1760LineGraph
noncomputable section
open Classical Private617
namespace FixGraph.Front.Replacement
open FixGraph.Front.Inversion
set_option maxHeartbeats 5300000
set_option maxRecDepth 60000

private theorem relaxBill {A Z L T D b O E : Rat} (lp : 0 ≤ L) (zp : 0 ≤ Z)
    (tp : 0 ≤ T) (lim : Z ≤ A)
    (h : D+Z*(A-Z)+(1+2*L)*T ≤ 2*b*O+2*L*E) :
    D ≤ 2*b*O+2*L*E := by
  have u := Rat.mul_nonneg zp (show 0 ≤ A-Z by grind)
  have v := Rat.mul_nonneg (show 0 ≤ 1+2*L by grind) tp
  grind

private theorem normalizeBill {O ρ k E b D L : Rat} (pos : 0 < ρ)
    (pb : 0 ≤ b) (u : O*ρ ≤ k*(E*ρ*ρ))
    (h : D ≤ 2*(b/ρ)*O+2*L*E) :
    D*ρ*ρ ≤ 2*((L+k*b)*(E*ρ*ρ)) := by
  have v := Rat.mul_le_mul_of_nonneg_right h (qSquare ρ)
  have t := Rat.mul_le_mul_of_nonneg_left u pb
  have y : (b/ρ)*ρ*(O*ρ) = b*(O*ρ) := by rw [Rat.div_mul_cancel (by grind)]
  grind

variable {V U : Type} [Space V] [Space U]
variable {W : V → Prop} {F : Graph (V × U)} {ρ k m L b : Rat} {r K : Int}
variable {A : V × U → Prop} {f : V × U → V × U}

theorem emptyRate (best : Best F (fun z => W z.1) A)
    (c : Chooses F (fun z => W z.1) A f)
    (pos : 0 < ρ) (small : (over F (fun z => W z.1) A:Rat)*ρ ≤ 0) :
    (debtIn F A (blockAt F (fun z => W z.1) A f):Rat)*ρ*ρ ≤ 0 := by
  have h : (over F (fun z => W z.1) A:Rat) ≤ 0 :=
    canR pos (by rw [Rat.zero_mul]; exact small)
  have e : over F (fun z => W z.1) A ≤ 0 := Rat.intCast_le_intCast.mp h
  have b : (debtIn F A (blockAt F (fun z => W z.1) A f):Rat) ≤ 0 :=
    Rat.intCast_le_intCast.mpr (noExtraDebt best c e)
  have w := Rat.mul_le_mul_of_nonneg_right b (qSquare ρ)
  rw [Rat.zero_mul] at w
  rw [Rat.mul_assoc]
  exact w

/-- CopyBill in row units, with no discarded incidence slack charged
twice. The line used on each point is supplied for the same f. -/
theorem billScaled (best : Best F (fun z => W z.1) A) (s : size A=K)
    (c : Chooses F (fun z => W z.1) A f)
    (pos : 0 < ρ) (pb : 0 ≤ b) (pl : 0 ≤ L) (lag : 0 ≤ binLag F W r K ρ)
    (u : (over F (fun z => W z.1) A:Rat)*ρ ≤ k*binLag F W r K ρ)
    (high : k*binLag F W r K ρ ≤ m)
    (lines : perPoint F (fun z => W z.1) A f r ρ m L b) :
    (debtIn F A (blockAt F (fun z => W z.1) A f):Rat)*ρ*ρ ≤
      2*((L+k*b)*binLag F W r K ρ) := by
  let X := fun z : V × U => W z.1
  let Z := Inversion.multi F X A
  let B := m/ρ
  have top : (over F X A:Rat) ≤ B := by
    apply canR pos
    unfold B
    rw [Rat.div_mul_cancel (by grind)]
    exact Rat.le_trans u high
  have nnZ : 0 ≤ (size Z:Rat) := Rat.intCast_nonneg.mpr (sz _)
  have lim : (size Z:Rat) ≤ B := Rat.le_trans (Rat.intCast_le_intCast.mpr (multiBound best)) top
  have vt : 0 ≤ (vol F Z:Rat) := by
    apply Rat.intCast_nonneg.mpr
    exact nonneg fun _ => Int.mul_nonneg (nn _) (nonneg fun _ => Int.mul_nonneg (nn _) (nn _))
  rw [copyLagEq] at u lag ⊢
  apply normalizeBill pos pb u
  by_cases p : 0 < B
  · have t := copyBill best c (r*num U) p pl top lines
    dsimp only at t
    rw [s] at t
    exact relaxBill pl nnZ vt lim t
  · have lo : over F X A ≤ 0 :=
      Rat.intCast_le_intCast.mp (show (over F X A:Rat) ≤ 0 by grind)
    have l : (debtIn F A (blockAt F X A f):Rat) ≤ 0 :=
      Rat.intCast_le_intCast.mpr (noExtraDebt best c lo)
    have ins := Rat.intCast_nonneg.mpr (overNN _ _ _ best)
    have bar : 0 ≤ b/ρ := by
      apply canR pos
      rw [Rat.zero_mul,Rat.div_mul_cancel (by grind)]
      exact pb
    have en : 0 ≤ ((vol F X + K*(r*num U)*(r*num U) - 2*(r*num U)*size X:Int):Rat) := by
      apply canR pos
      apply canR pos
      rw [Rat.zero_mul,Rat.zero_mul]
      exact lag
    have v := Rat.mul_nonneg bar ins
    have t := Rat.mul_nonneg pl en
    unfold X at *
    grind

end FixGraph.Front.Replacement
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.billScaled
