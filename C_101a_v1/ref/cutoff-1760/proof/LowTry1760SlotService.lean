/- Derived from SlotService.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760SlotLabels
import LowTry1760ServedAtoms
import LowTry1760ClearService
noncomputable section
open Classical
namespace FixGraph.Front.Extension
open Replacement Inversion
set_option maxHeartbeats 5200000
set_option maxRecDepth 65000

variable {V U : Type} [Space V] [Space U] {G : Graph V}
variable {P Q X L W skip : V → Prop} {H : V → V → Prop}
variable {m d : V → Int} {f : V × U → V} {r : Int}
variable {ρ α δ y : Rat}

variable {O : V → Prop} {M loss : V → Rat} {D : Rat}

theorem slotDebit (pn : 0 < num U) (unit : (num U:Rat)*α=ρ)
    (debit : ∀ i, O i → (num U:Rat)*loss i=(d i:Rat)*ρ) :
    (onS O d:Rat)*α ≤ rows O loss := by
  have e : (num U:Rat)*rows O loss=(onS O d:Rat)*ρ := by
    rw [←qMul,qEq debit,qRight,qCast]
  apply Rat.le_of_mul_le_mul_left _ (Rat.intCast_pos.mpr pn)
  rw [e,←unit]
  grind

/-- Realize the fractional service once. Both the column caps and
the served weights use this fixed assignment and the same atom scale. -/
theorem restingService (frame : Frame G P r)
    (subL : ∀ i, L i → P i) (heavy : HasHeavy G P L W)
    (pm : ∀ i, L i → 0 ≤ M i) (pos : ∀ i, L i → 0 ≤ loss i)
    (pr : 0 < ρ) (limit : rows L loss ≤ D)
    (paid : ∀ i x, resting G L Q X i → W x → G.adj x i →
      (size (through G P W i x):Rat)*ρ ≤ (size (offeredList G P skip i x):Rat)*ρ*M i+loss i) :
    let O := resting G L Q X
    ∃ (N : Nat) (m d : V → Int) (f : V × Fin N → V) (α : Rat),
      0 < num (Fin N) ∧ 0 ≤ α ∧ (num (Fin N):Rat)*α=ρ ∧
      OfferedService G P O W skip m d f ∧
      (∀ i, O i → 0 ≤ m i ∧ (m i:Rat) ≤ (num (Fin N):Rat)*M i) ∧
      Served W (servedRatio G P O W f) ρ D := by
  intro O
  have lit (i : V) (oi : O i) : L i := oi.1
  have sub (i : V) (oi : O i) := subL i (lit i oi)
  have one : OneLight G O W := fun x i j wx oi oj =>
    oneFromHeavy frame subL heavy x i j wx (lit i oi) (lit j oj)
  obtain ⟨N,m,d,f,pn,c,b,s⟩ := rationalService frame.free sub one M loss
    (fun i oi => pm i (lit i oi)) (fun i oi => pos i (lit i oi)) pr paid
  let α := ρ/(num (Fin N):Rat)
  have q := Rat.intCast_pos.mpr pn
  have p : 0 ≤ α := by
    unfold α
    rw [Rat.div_def]
    exact Rat.le_of_lt (Rat.mul_pos pr (Rat.inv_pos.mpr q))
  have unit : (num (Fin N):Rat)*α=ρ := by
    rw [Rat.mul_comm]
    exact Rat.div_mul_cancel (by grind)
  refine ⟨N,m,d,f,α,pn,p,unit,s,?_,?_⟩
  · intro i oi
    rw [←Rat.intCast_nonneg,←c i]
    exact ⟨Rat.mul_nonneg (Rat.le_of_lt q) (pm i (lit i oi)),Rat.le_refl⟩
  · apply serveActual s sub pn unit p
    exact Rat.le_trans (slotDebit pn unit b) (Rat.le_trans (partOfPool pos lit) limit)

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.restingService
