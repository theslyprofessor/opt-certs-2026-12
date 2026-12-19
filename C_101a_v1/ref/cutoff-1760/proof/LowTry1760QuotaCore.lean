/- Derived from QuotaCore.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760ArrivalBudget
import Bonus

/-! The quota proof can use any disjoint core. A full-threshold
    light row uses its private clique, a discounted one the assigned
    enlargement and a heavy row the partition part. -/
noncomputable section
open Classical FixGraph.Front.Inversion FixGraph.Front.Replacement
namespace FixGraph.Front.Extension
set_option maxHeartbeats 4000000

variable {V : Type} [Space V] {G : Graph V} {P A B C : V → Prop}
variable {ρ n b d t : Rat} {x : V → Rat} {r : Int}

/-- Twice the normalized slack of the local inequality on C. -/
def slack2 (G : Graph V) (C : V → Prop) (ρ : Rat) : Rat :=
  (debt G C:Rat)*ρ*ρ - 2*(1-ρ)*((size C:Rat)*ρ-1)

structure Core (G : Graph V) (C A : V → Prop) (ρ n d : Rat) (x : V → Rat) : Prop where
  dis : ∀ v, C v → A v → False
  pos : 0 < d
  nonneg : 0 ≤ n
  funds : slack2 G C ρ ≤ 2*n*d
  nn : ∀ v, A v → 0 ≤ x v
  cap : ∀ v, A v → x v + missed G C ρ v + d + n/2 + ρ ≤ 1

/-- Every subset up to one vertex beyond the quota has a usable
    local charge. This also applies at a zero quota. -/
theorem Core.partialCost (c : Core G C A ρ n d x)
    (frame : Frame G P r) (pρ : 0 ≤ ρ) (unit : (r:Rat)*ρ=1)
    {S : V → Prop} (sub : ∀ v, S v → A v) (small : (size S:Rat)*ρ ≤ n+ρ) :
    ρ*rows S x + (size S:Rat)*ρ*(d+(n+ρ-(size S:Rat)*ρ)/2) ≤ n*d := by
  let t := d+(n+ρ-(size S:Rat)*ρ)/2
  have a : Allowed G C S ρ (fun v => t + x v) := by
    refine allowBonus (n:=(size S:Rat)*ρ) (x:=x)
      (fun v p q => c.dis v p (sub v q))
      (by have := c.pos; unfold t; grind)
      (fun v p => c.nn v (sub v p)) ?_ (by grind)
    intro v pv
    have := c.cap v (sub v pv)
    unfold t
    grind
  have pay := a.pay frame pρ unit
  rw [qAdd,qConst] at pay
  have paid := Rat.mul_le_mul_of_nonneg_right pay pρ
  have guard := c.funds
  unfold slack2 at guard
  unfold t at paid
  have un := congrArg (fun z => 2*(1-ρ)*z) unit
  grind

theorem Core.quota (c : Core G C A ρ n d x)
    (frame : Frame G P r) (pρ : 0 ≤ ρ) (unit : (r:Rat)*ρ=1) :
    (size A:Rat)*ρ ≤ n := by
  obtain ⟨k,lo,hi,fit,last⟩ := lastFits n ρ c.nonneg (sz A)
  rcases last with eq|gt
  · rw [←eq]; exact fit
  by_cases eq : k=size A
  · rw [←eq]; exact fit
  obtain ⟨S,sub,count⟩ := trimSet (W:=A) (k:=k+1) (by omega) (by omega)
  have h : (size S:Rat)=(k:Rat)+1 := by rw [count,Rat.intCast_add,Rat.intCast_ofNat]
  have small : (size S:Rat)*ρ ≤ n+ρ := by rw [h]; grind
  have pay := c.partialCost frame pρ unit sub small
  have u := Rat.mul_nonneg pρ (qNonneg (fun v (p : S v) => c.nn v (sub v p)))
  have spare := Rat.mul_nonneg (Rat.mul_nonneg (Rat.intCast_nonneg.mpr (sz S)) pρ)
    (show 0 ≤ n+ρ-(size S:Rat)*ρ by grind)
  have bad := (Rat.mul_lt_mul_right c.pos).mpr (show n < (size S:Rat)*ρ by rw [h]; exact gt)
  grind

theorem Core.bonus (c : Core G C A ρ n d x)
    (frame : Frame G P r) (pρ : 0 ≤ ρ) (unit : (r:Rat)*ρ=1) (bd : d ≤ b) :
    ∃ y : V → Rat, (∀ v, A v → rebated n b (x v) (y v)) ∧
      rows A y ≤ rows A x + (size A:Rat)*((n-(size A:Rat)*ρ)/2) := by
  have lim := c.quota frame pρ unit
  have a := c.partialCost frame pρ unit (S:=A) (fun _ p => p) (by grind)
  have u := Rat.mul_nonneg (show 0 ≤ n-(size A:Rat)*ρ by grind) (show 0 ≤ b-d by grind)
  have s := Rat.mul_nonneg (Rat.mul_nonneg (Rat.intCast_nonneg.mpr (sz A)) pρ) pρ
  exact rationalBonus pρ (by have := c.pos; grind) c.nn lim (by grind)

/-- A row's core used for the quota may differ from the actual
    primary row against which credits are paid. -/
theorem Core.credits (c : Core G C A ρ n d x)
    (frame : Frame G P r) (pρ : 0 ≤ ρ) (unit : (r:Rat)*ρ=1) (bd : d ≤ b)
    (dis : ∀ v, B v → A v → False) (pt : 0 ≤ t)
    (cap : ∀ v, A v → t+x v + missed G B ρ v + (n-ρ)/2 ≤ 1-ρ) :
    ∃ y : V → Rat, (∀ v, A v → rebated n b (x v) (y v)) ∧
      Allowed G B A ρ (fun v => t+y v) := by
  obtain ⟨y,rule,sum⟩ := c.bonus frame pρ unit bd
  have nn (v : V) (p : A v) := Rat.le_trans (c.nn v p) (rule v p).1
  exact ⟨y,rule,allowBonus dis pt nn cap sum⟩

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Core.credits
