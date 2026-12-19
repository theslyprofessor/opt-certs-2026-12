/- Derived from WindowDemand.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760DemandLedger
import LowTry1760SpecialRows
import LowTry1760UnionExcess
import LowTry1760FinishDemand

/-! Apply to the actual stopped row. No post-choice estimates on the
    heavy partition or any supplied credit hypotheses are required. -/
noncomputable section
open Classical Private617 FixGraph.Front.Inversion FixGraph.Front.Replacement
namespace FixGraph.Front.Extension
set_option maxHeartbeats 5500000
set_option maxRecDepth 48000

variable {V : Type} [Space V] {G : Graph V} {P L W : V → Prop}
variable {r prev : Nat} {tail : Rat} {v : Row}
variable {A H : V → V → Prop} {k : V → Int}

theorem windowDemand (hr : 1760 ≤ r) (order : num V = (r:Int)*r+1)
    (frame : Frame G P (r:Int)) (ok : rowOK v 1760 prev tail = true)
    (cb : ∀ i, L i → rowDef G P r i ≤ v.a)
    (t : StrongRemoved G P L W A k (v.w*(r:Rat)) (v.V*(r:Rat)))
    (slots : ∀ i, L i → Places ((r:Int)-size (sole G P i)) (k i) (1-v.w-v.p0))
    (split : IsSplit W (heavyLabels P L) H) :
    let ρ := (r:Rat)⁻¹
    let B := primary G P L A H
    (∃ l F, Ledger G P L W A H ρ (1/1760) v l F) ∧
    (∀ i, L i → addedMass A ρ i ≤ v.a*factorL v) ∧
    (∀ i x, P i → B i x → v.s ≤ missed G (B i) ρ x →
      size (supportAt G L P x) ≤ 1) ∧
    (∀ i x, P i → B i x → size (supportAt G L (fun j => P j ∧ j≠i) x) ≤ 1) := by
  intro ρ B
  have g : LightGuard v (1/1760) := by
    simpa only [Rat.natCast_ofNat] using lightGuard ok
  have rp : 0 < (r:Rat) := Rat.natCast_pos.mpr (by omega)
  have p : 0 < ρ := Rat.inv_pos.mpr rp
  have unit : ((r:Int):Rat)*ρ=1 := by
    rw [Rat.intCast_natCast]
    exact Rat.mul_inv_cancel _ (by grind)
  have unit' : (r:Rat)*ρ=1 := Rat.mul_inv_cancel _ (by grind)
  have raw : Removed G P L W A k (v.w*((r:Int):Rat)) (v.V*((r:Int):Rat)) := by
    rw [Rat.intCast_natCast]
    exact t.toRemoved
  have small (i : V) (li : L i) : (((r:Int)-size (sole G P i):Int):Rat)*ρ ≤ v.a := by
    unfold ρ
    rw [←Rat.div_def]
    exact cb i li
  have adv (i : V) (li : L i) : addedMass A ρ i ≤ v.a*factorL v :=
    (assignmentUpper raw g (Rat.le_of_lt p) (slots i li) li rfl (small i li)).2.1
  refine ⟨demandLedger frame order p (invAt1760 hr) unit g raw slots small split,
    adv,?_,fun _ _ pi px => pairSupport frame t.toRemoved split pi px⟩
  intro i x pi px hi
  have q := congrArg (fun z => v.w*z) unit'
  have safe := g.safe
  exact singleSupport frame t split pi px (Rat.le_of_lt p)
    (Rat.le_of_lt (Rat.mul_pos g.pw rp)) adv (by grind) hi

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.windowDemand
