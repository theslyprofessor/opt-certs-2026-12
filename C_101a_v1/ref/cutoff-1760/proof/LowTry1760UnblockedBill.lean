/- Derived from UnblockedBill.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760OrdinarySkip
import LowTry1760OrdinaryBill
import PairCosts

/-! The paid remnant bounds the entire rectangle of ordinary rows and
    prescribed points after discarding blocked columns. -/
noncomputable section
open Classical Private617 FixGraph.Front.Inversion FixGraph.Front.Replacement
namespace FixGraph.Front.Extension
set_option maxHeartbeats 4800000
set_option maxRecDepth 56000

variable {V : Type} [Space V] {G : Graph V}
variable {P L W O X skip : V → Prop} {A H : V → V → Prop}
variable {ρ e j p z : Rat} {v : Row} {l M : V → Rat} {F : V → V → Rat}

theorem Ledger.unblockedBill (book : Ledger G P L W A H ρ e v l F)
    (g : LightGuard v e) (pr : 0 ≤ ρ) (ep : ρ ≤ e) (top : 2*v.l < v.V)
    (control : Controlled (lower v e) (highDiscount v e) (capAt v e j p))
    (checked : capOk v e j p = true)
    (block : Blocking G P O X skip ρ l)
    (lit : ∀ i, O i → L i) (out : ∀ i x, O i → X x → ¬lightPart G P A i x)
    (pay : ∀ i, O i → ServiceCap v e j p (l i) (M i))
    (limit : rows O (fun i => rows X (F i)) ≤ z) :
    rows O (fun i => rows X (fun x => M i*((size (leftover G P skip i x):Rat)*ρ))) ≤
      remnant v e j p z := by
  let S := fun a : V × V => O a.1 ∧ X a.2
  let N := fun a : V × V => size (leftover G P skip a.1 a.2)
  let T := fun a => S a ∧ 0 < N a
  let credit := fun a : V × V => F a.1 a.2
  let cost := fun a : V × V => M a.1*((N a:Rat)*ρ)
  have nn (a : V × V) (h : S a) : 0 ≤ credit a := by
    have v := book.lit a.1 (lit _ h.1)
    unfold lightEarned at v
    exact v.nn _
  have cap : rows S credit ≤ z := by
    unfold S
    rw [rowsRect]
    exact limit
  have pz := Rat.le_trans (qNonneg nn) cap
  have tz := Rat.le_trans (partOfPool nn (S:=T) (fun _ h => h.1)) cap
  have eq : rows S cost = rows T cost := by
    rw [qRestrict (S:=T) (L:=S) (fun _ h => h.1)]
    apply qEq
    intro a h
    by_cases q : T a
    · rw [pos q,Rat.intCast_ofNat,Rat.one_mul]
    have small : ¬0 < N a := fun b => q ⟨h,b⟩
    have lo : 0 ≤ N a := sz _
    have zero : N a=0 := by omega
    unfold cost
    rw [zero,Rat.intCast_zero,Rat.zero_mul,Rat.mul_zero,Rat.mul_zero]
  change rows O (fun i => rows X (fun x => cost (i,x))) ≤ _
  rw [←rowsRect O X cost,eq]
  refine book.ordinaryBill (i:=Prod.fst) (y:=Prod.snd) (S:=T) (M:=fun a => M a.1)
    g (Rat.le_trans pr ep) top control checked (fun _ h => lit _ h.1.1) ?_
    (fun _ h => pay _ h.1.1) ?_ pz tz
  · intro a h
    exact ⟨out a.1 a.2 h.1.1 h.1.2,
      Rat.le_of_lt (block.exactCost a.1 a.2 h.1.1 h.1.2 h.2).1⟩
  intro a h
  have t := (block.exactCost a.1 a.2 h.1.1 h.1.2 h.2).2
  apply Rat.mul_le_mul_of_nonneg_left _ (pay _ h.1.1).nn
  unfold N
  grind

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Ledger.unblockedBill
