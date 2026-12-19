/- Derived from ArrivalBudget.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760Fallback
import LowTry1760PartVolume
import LowTry1760SparseW

/-! The global spare comes from the one vertex beyond r².
    Every arrival is charged exactly once per row it enters.
    Within a row it is only the sum of the charges that matters. -/
noncomputable section
open Classical FixGraph.Front.Inversion FixGraph.Front.Replacement
namespace FixGraph.Front.Extension
set_option maxHeartbeats 3500000

variable {V J : Type} [Space V] [Space J]
variable {G : Graph V} {P A B : V → Prop} {r : Int} {ρ σ : Rat}
variable {f : V → Rat}

def totalCredit (L : J → Prop) (T : J → V → Prop) (F : J → V → Rat) (v : V) :=
  rows L (fun i => (I (T i v):Rat)*F i v)

structure Allowed (G : Graph V) (B A : V → Prop) (ρ : Rat) (f : V → Rat) : Prop where
  dis : ∀ v, B v → A v → False
  nn : ∀ v, A v → 0 ≤ f v
  cost : 2*rows A f + 2*rows A (missed G B ρ) + ((size A:Rat)*(size A:Rat)-(size A:Rat))*ρ
    ≤ 2*(1-ρ)*(size A:Rat)

theorem Allowed.pay (a : Allowed G B A ρ f) (frame : Frame G P r)
    (pρ : 0 ≤ ρ) (unit : (r:Rat)*ρ=1) :
    2*((1-ρ)*((size B:Rat)-(r:Rat)) + rows A f) ≤ (debt G B:Rat)*ρ := by
  have c := unionCut a.dis
  have h := debtLow frame (fun v => B v ∨ A v)
  rw [cutSize c,debtCut c] at h
  have lim := sharpDebt G A
  have hq := Rat.intCast_le_intCast.mpr h
  have dq := Rat.intCast_le_intCast.mpr lim
  simp only [Rat.intCast_mul,Rat.intCast_add,Rat.intCast_sub,Rat.intCast_ofNat] at hq dq
  have q := Rat.mul_le_mul_of_nonneg_right hq pρ
  have d := Rat.mul_le_mul_of_nonneg_right dq pρ
  have u := congrArg (fun z => z*((size B:Rat)+(size A:Rat)-(r:Rat))) unit
  have price := a.cost
  unfold missed at price
  rw [qRight,qCast] at price
  grind

/-- This is the form used for comparing a row's whole rebate with
    the unspent charge. It never bounds a rebate by the mean pointwise. -/
theorem allowBonus {x y : V → Rat} {t n : Rat}
    (dis : ∀ v, B v → A v → False) (pt : 0 ≤ t) (py : ∀ v, A v → 0 ≤ y v)
    (cap : ∀ v, A v → t+x v + missed G B ρ v + (n-ρ)/2 ≤ 1-ρ)
    (total : rows A y ≤ rows A x+(size A:Rat)*((n-(size A:Rat)*ρ)/2)) :
    Allowed G B A ρ (fun v => t+y v) := by
  refine ⟨dis,fun v p => by have := py v p; grind,?_⟩
  have h := qMono cap
  rw [qAdd,qAdd,qAdd,qConst,qConst,qConst] at h
  rw [qAdd,qConst]
  grind

variable {L : J → Prop} {T C : J → V → Prop} {F : J → V → Rat}

theorem creditTotal (L : J → Prop) (T : J → V → Prop) (F : J → V → Rat) :
    rows (allV V) (totalCredit L T F) = rows L (fun i => rows (T i) (F i)) := by
  unfold totalCredit
  rw [turnRows]
  exact qEq fun i _ => (qRestrict (L:=allV V) (S:=T i) (fun _ _ => trivial) (F i)).symm

theorem creditNN (a : ∀ i, L i → Allowed G (C i) (T i) ρ (F i)) (v : V) :
    0 ≤ totalCredit L T F v := by
  apply qNonneg
  intro i p
  by_cases h : T i v
  · rw [pos h,Rat.intCast_ofNat,Rat.one_mul]
    exact (a i p).nn v h
  rw [neg h,Rat.intCast_ofNat,Rat.zero_mul]
  exact Rat.le_refl

theorem totalBudget (frame : Frame G P r) (order : num V = r*r+1)
    (numL : size L=r) (split : IsSplit (allV V) L C)
    (pρ : 0 ≤ ρ) (unit : (r:Rat)*ρ=1)
    (a : ∀ i, L i → Allowed G (C i) (T i) ρ (F i)) :
    (1-ρ)*ρ + ρ*rows (allV V) (totalCredit L T F) ≤ (debtIn G L C:Rat)*ρ*ρ/2 := by
  have h := qMono (fun i p => (a i p).pay frame pρ unit)
  rw [qMul,qAdd,qMul,qSub,qCast,qConst,split.total,allSize,order,numL,
    Rat.intCast_add,Rat.intCast_mul,Rat.intCast_ofNat,qRight,qCast] at h
  have hp := Rat.mul_le_mul_of_nonneg_right h pρ
  rw [creditTotal]
  unfold debtIn
  grind

theorem forcedDemand (frame : Frame G P r) (order : num V = r*r+1)
    (numL : size L=r) (split : IsSplit (allV V) L C)
    (pρ : 0 < ρ) (uρ : ρ < 1) (unit : (r:Rat)*ρ=1) (pσ : 0 < σ)
    (a : ∀ i, L i → Allowed G (C i) (T i) ρ (F i)) :
    demanded G L C ρ σ (totalCredit L T F) :=
  fromArrivals split pρ uρ pσ (fun v _ => creditNN a v)
    (totalBudget frame order numL split (Rat.le_of_lt pρ) unit a)

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.forcedDemand
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.allowBonus
