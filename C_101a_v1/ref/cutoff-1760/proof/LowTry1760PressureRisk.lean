/- Derived from PressureRisk.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760PressureSkip
import LowTry1760RemnantRisk

/-! Price the actual unary hazard with the same blocked set as the
    list allocations. The lower mass bound is needed only on W. -/
noncomputable section
open Classical Private617 FixGraph.Front.Inversion FixGraph.Front.Replacement
namespace FixGraph.Front.Extension
set_option maxHeartbeats 6700000
set_option maxRecDepth 64000

variable {V U : Type} [Space V] [Space U] {G : Graph V}
variable {P L W O X skip T : V → Prop} {A H C : V → V → Prop}
variable {j p z α δ B u : Rat} {v : Row} {l M : V → Rat} {F : V → V → Rat}
variable {r i prev : Nat} {k m d : V → Int} {f : V × U → V}

theorem Pressure.unaryRisk (a : Pressure G P L W A H r prev i B u v k l F)
    (hr : 1760 ≤ r) (arg : (j=1 ∧ p=v.p1) ∨ (j=2 ∧ p=v.p2))
    (block : Blocking G P O X skip (r:Rat)⁻¹ l)
    (lit : ∀ i, O i → L i) (non : ∀ i x, O i → X x → ¬G.adj x i)
    (pay : ∀ i, O i → ServiceCap v (1/1760) j p (l i) (M i))
    (limit : rows O (fun i => rows X (F i)) ≤ z)
    (s : Slots G P O W skip T C m d f)
    (pr : 0 ≤ α) (unit : (num U:Rat)*α=(r:Rat)⁻¹)
    (ready : ∀ i, T i → 0 < slotMass G P O W X C f α i)
    (ordinary : ∀ i, O i → 0 ≤ m i ∧ (m i:Rat) ≤ (num U:Rat)*M i)
    (floor : ∀ i x, T i → C i x → W x → δ ≤ slotMass G P O W X C f α i) :
    δ*rows T (fun i => hazard G X (slotFlow G P O W X C f i)) ≤
      remnant v (1/1760) j p z := by
  have checked : capOk v (1/1760) j p = true := by
    obtain ⟨A,B⟩ := bothCaps a.stop.checked
    rcases arg with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact A
    exact B
  have pρ := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (show 0 < r by omega)))
  exact Rat.le_trans (s.riskBill pr unit ready ordinary floor)
    (a.ledger.remnantRisk a.stop.row (by rw [Rat.natCast_ofNat]) pρ (invAt1760 hr)
      arg checked block lit (a.outsideOrdinary lit non) pay limit s.fixed)

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Pressure.unaryRisk
