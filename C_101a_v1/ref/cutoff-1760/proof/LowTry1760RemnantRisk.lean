/- Derived from RemnantRisk.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760UnblockedBill
import LowTry1760SlotRisk

/-! Convert the double sum to the precise graph risk set used by
    slot sampling. A column hit by both prescribed points need only
    be counted once. -/
noncomputable section
open Classical Private617 FixGraph.Front.Inversion FixGraph.Front.Replacement
namespace FixGraph.Front.Extension
set_option maxHeartbeats 4800000
set_option maxRecDepth 58000

variable {V : Type} [Space V] {G : Graph V}
variable {P L W O X skip : V → Prop} {A H C : V → V → Prop}
variable {ρ e j p z : Rat} {v : Row} {l M : V → Rat} {F : V → V → Rat}

theorem riskUnion {i : V} (fixed : C i=sole G P i) (X skip : V → Prop) :
    size (riskSet G X skip C i) ≤ onS X (fun x => size (leftover G P skip i x)) := by
  unfold size
  rw [onSum]
  apply mono
  intro y
  rw [onI]
  by_cases a : riskSet G X skip C i y
  · rw [pos a]
    obtain ⟨b,n,x,q,adj⟩ := a
    rw [fixed] at b
    rw [←sing x]
    apply sizeMono (P:=fun z => z=x)
    rintro z rfl
    exact ⟨q,⟨b,G.sym adj⟩,n⟩
  rw [neg a]
  exact sz _

theorem Ledger.remnantRisk {R prev : Nat} {tail : Rat}
    (book : Ledger G P L W A H ρ e v l F) (ok : rowOK v R prev tail = true)
    (defn : e = 1/(R:Rat)) (pr : 0 ≤ ρ) (ep : ρ ≤ e)
    (arg : (j=1 ∧ p=v.p1) ∨ (j=2 ∧ p=v.p2)) (checked : capOk v e j p = true)
    (block : Blocking G P O X skip ρ l)
    (lit : ∀ i, O i → L i) (out : ∀ i x, O i → X x → ¬lightPart G P A i x)
    (pay : ∀ i, O i → ServiceCap v e j p (l i) (M i))
    (limit : rows O (fun i => rows X (F i)) ≤ z)
    (fixed : ∀ i, O i → C i=sole G P i) :
    rows O (fun i => M i*ρ*(size (riskSet G X skip C i):Rat)) ≤ remnant v e j p z := by
  subst e
  obtain ⟨top,control⟩ := regularOfRow ok arg
  have b := book.unblockedBill (lightGuard ok) pr ep top control checked block lit out pay limit
  apply Rat.le_trans _ b
  apply qMono
  intro i oi
  have c := Rat.intCast_le_intCast.mpr (riskUnion (fixed _ oi) X skip)
  have t := Rat.mul_le_mul_of_nonneg_right c (Rat.mul_nonneg (pay i oi).nn pr)
  rw [qMul,qRight,qCast]
  grind

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Ledger.remnantRisk
