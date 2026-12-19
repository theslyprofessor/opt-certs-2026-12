/- Derived from BandReturn.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760BinCosts
import LowTry1760RestoreFee
import LowTry1760Relabel
noncomputable section
open Classical Private617
namespace FixGraph.Front.Replacement
open FixGraph.Front.Inversion
set_option maxHeartbeats 4200000
set_option maxRecDepth 60000

variable {V U J I' : Type} [Space V] [Space U] [Space J] [Space I']
variable {G : Graph V} {W : V → Prop} {F : Graph (V × U)}
variable {S : J → Prop} {C : J → V × U → Prop} {T : I' → Prop} {D : I' → V → Prop}
variable {ρ R δ τ : Rat}

omit [Space U] in
theorem leastTransfer (m : LeastDebt G W T D) {D' : J → V → Prop}
    (s : IsSplit W S D') (labels : size T = size S) (R : Rat) :
    (debtIn G T D:Rat)*R*R/2 ≤ (debtIn G S D':Rat)*R*R/2 := by
  have h := Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr (m.compare s labels)) (qSquare R)
  apply canR (show (0:Rat)<2 by grind)
  rw [Rat.div_mul_cancel (by grind),Rat.div_mul_cancel (by grind)]
  grind

omit [Space I'] in
theorem allPool (s : IsSplit (fun z : V × U => W z.1) S C) :
    pool S C = fun z => W z.1 := by
  funext z
  apply propext
  constructor
  · rintro ⟨i,pi,c⟩
    exact s.inside pi c
  · intro p
    have h : 0 < size (fun i => S i ∧ C i z) := by rw [s.multiplicity,pos p]; omega
    obtain ⟨i,a,b⟩ := someP h
    exact ⟨i,a,b⟩

/-- An assignment of the copies costing τδ gives a bound for every
minimum partition with the same label count, even if the assignment
depends on the chosen bin. Added internal edges cost at most b. -/
theorem rawReturn (m : LeastDebt G W T D) (labels : size T = size S)
    (extendsG : ∀ x y : V × U, G.adj x.1 y.1 → F.adj x y)
    (s : IsSplit (fun z : V × U => W z.1) S C) (n : 0 < num U)
    (hρ : (num U:Rat)*ρ=R)
    (internal : (debtIn F S C:Rat)*ρ*ρ ≤ 2*(τ*δ)) :
    (debtIn G T D:Rat)*R*R/2 ≤ binMass G F W ρ + τ*δ := by
  let H := pull G (@Prod.fst V U)
  have sep : separated S C := fun _ _ _ i j a b => s.unique i j a b
  have volOnly := poolDelta (G:=H) sep extendsG
  rw [allPool s] at volOnly
  have fee := Rat.intCast_le_intCast.mpr volOnly
  rw [Rat.intCast_sub] at fee
  have mx := Rat.mul_le_mul_of_nonneg_right fee (qSquare ρ)
  have id := chargedDebt H F S C
  rw [←id] at internal
  obtain ⟨D',best,w⟩ := backScale s n hρ G
  apply Rat.le_trans (Rat.le_trans (leastTransfer m best.split labels R) w)
  let A := fun z : V × U => W z.1
  change (debtIn H S C:Rat)*ρ*ρ/2 ≤ ((vol F A:Rat)-(vol H A:Rat))*ρ*ρ/2 + τ*δ
  apply canR (show (0:Rat)<2 by grind)
  rw [Rat.add_mul,Rat.div_mul_cancel (by grind),Rat.div_mul_cancel (by grind)]
  unfold A
  grind

omit [Space V] [Space U] [Space J] [Space I'] in
/-- The clipped bin range in star is (min J β)/2. -/
theorem binRange {M b j β : Rat} (large : 2 < M) (nn : 0 ≤ δ)
    (jpay : δ+2*b ≤ j) (fpay : δ+2*(M-1)*b ≤ (M-1)*β) :
    b ≤ min j β/2 := by
  apply canR (show (0:Rat)<2 by grind)
  rw [Rat.div_mul_cancel (by grind)]
  apply leMinCaps (by grind)
  apply canR (show 0 < M-1 by grind)
  grind

end FixGraph.Front.Replacement
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.rawReturn
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.binRange
