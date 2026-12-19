/- Derived from Selector.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760Portions
noncomputable section
open Classical
namespace FixGraph.Front.Replacement
set_option maxHeartbeats 4400000
set_option maxRecDepth 60000

variable {J : Type} [Space J]
variable {P S : J → Prop} {α M D T E : Rat}
variable {f b d : J → Int}

def selectorOne (P : J → Prop) (f : J → Int) (w : J → Rat) :=
  rows P (fun i => w i*(f i:Rat))

def selectorTwo (P : J → Prop) (f : J → Int) (w : J → Rat) :=
  rows P (fun i => rows P (fun j => w i*w j*(off (fun i j => f i*f j) i j:Rat)))

theorem oneAff (P : J → Prop) (f : J → Int) : SeparateAffine (selectorOne P f) :=
  sumAff (F:=fun i w => w i*(f i:Rat)) P (fun i => linearAff i _)

theorem twoAff (P : J → Prop) (f : J → Int) : SeparateAffine (selectorTwo P f) := by
  let g := off (fun i j => f i*f j)
  apply sumAff (F:=fun i w => rows P (fun j => w i*w j*(g i j:Rat))) P
  intro i
  apply sumAff (F:=fun j w => w i*w j*(g i j:Rat)) P
  intro j
  exact bilinearAff i j _ (by rintro rfl; simp [g,off])

theorem oneAt (sub : ∀ i, S i → P i) {w : J → Rat}
    (vals : ∀ i, P i → w i=α*(I (S i):Rat)) (f : J → Int) :
    selectorOne P f w=α*(onS S f:Rat) := by
  rw [selectorOne,←qCast,qRestrict sub,←qMul]
  apply qEq
  intro i h
  rw [vals i h,Rat.mul_assoc]

theorem twoAt (sub : ∀ i, S i → P i) {w : J → Rat}
    (vals : ∀ i, P i → w i=α*(I (S i):Rat)) (f : J → Int) :
    selectorTwo P f w=α*α*((onS S f:Rat)*(onS S f:Rat)-
      (onS S (fun i => f i*f i):Rat)) := by
  let g := fun i j => f i*f j
  have diag : onS S (fun i => onS S (off g i)) =
      onS S f*onS S f - onS S (fun i => f i*f i) := by
    rw [offSum]
    simp only [g,onMul,onRight]
  rw [←Rat.intCast_mul,←Rat.intCast_sub,←diag,←qCast,qRestrict sub,←qMul,selectorTwo]
  apply qEq
  intro i hi
  rw [←qCast,qRestrict sub,←qMul,←qMul]
  apply qEq
  intro j hj
  rw [vals i hi,vals j hj]
  unfold g
  grind

def selectCharge (P : J → Prop) (M D T E : Rat) (f b d : J → Int) (w : J → Rat) :=
  M*selectorOne P f w-selectorOne P b w-(2*D)*selectorOne P d w-selectorTwo P d w-
    E*(selectorTwo P (fun _ => 1) w+(2*T)*selectorOne P (fun _ => 1) w)

theorem chargeAff (P : J → Prop) (M D T E : Rat) (f b d : J → Int) :
    SeparateAffine (selectCharge P M D T E f b d) :=
  minusAff (minusAff (minusAff (minusAff (mulAff M (oneAff P f)) (oneAff P b))
    (mulAff (2*D) (oneAff P d))) (twoAff P d))
    (mulAff E (addAff (twoAff P (fun _ => 1)) (mulAff (2*T) (oneAff P (fun _ => 1)))))

def selIneq (S : J → Prop) (M D T E : Rat) (f b d : J → Int) (α : Rat) :=
  M*α*(onS S f:Rat) ≤ α*(onS S b:Rat) +
    (α*(onS S d:Rat)+D)*(α*(onS S d:Rat)+D) -
    α*α*(onS S (fun i => d i*d i):Rat) +
    E*((α*(size S:Rat)+T)*(α*(size S:Rat)+T)-α*α*(size S:Rat))

theorem compareSelector (sub : ∀ i, S i → P i) {w : J → Rat}
    (vals : ∀ i, P i → w i=α*(I (S i):Rat)) :
    selectCharge P M D T E f b d w ≤ D*D+E*(T*T) ↔ selIneq S M D T E f b d α := by
  unfold selectCharge selIneq
  rw [oneAt sub vals,oneAt sub vals,oneAt sub vals,twoAt sub vals,
    twoAt sub vals,oneAt sub vals]
  simp only [Int.mul_one,onConst]
  constructor <;> intro <;> grind

/-- Diagonal cancellation in both squares, valid even when an empty
or singleton subunion is selected. Each diagonal term is displayed
explicitly so that the two signs can be audited separately. -/
theorem averageClasses
    (pay : ∀ S : J → Prop, (∀ i, S i → P i) → selIneq S M D T E f b d 1)
    (lo : 0 ≤ α) (hi : α ≤ 1) :
    selIneq P M D T E f b d α := by
  have vals (i : J) (p : P i) : α = α*(I (P i):Rat) := by simp [pos p]
  apply (compareSelector (w:=fun _ => α) (fun _ h => h) vals).mp
  obtain ⟨w,h,atP⟩ := corners (chargeAff P M D T E f b d) (fun _ => α)
    (L:=P) (fun _ _ => ⟨lo,hi⟩)
  let S := fun i => P i ∧ w i=1
  have sub : ∀ i, S i → P i := fun _ u => u.1
  have cut (i : J) (p : P i) : w i=1*(I (S i):Rat) := by
    rcases atP i p with c|c <;> simp [S,c,p,I]
  exact Rat.le_trans h ((compareSelector sub cut).mpr (pay S sub))

end FixGraph.Front.Replacement
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.averageClasses
