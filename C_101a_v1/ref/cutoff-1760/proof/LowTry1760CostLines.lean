/- Derived from CostLines.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760ExpenseRule
import LowTry1760SelectedCost
noncomputable section
open Classical Private617
namespace FixGraph.Front.Inversion
open FixGraph.Front.Replacement (canR)
set_option maxHeartbeats 5700000
set_option maxRecDepth 60000

variable {V U : Type} [Space V] [Space U]
variable {G : Graph V} {P L W : V → Prop} {r : Int} {w : V → Rat}
variable {F : Graph (V × U)} {A : V × U → Prop} {f : V × U → V × U}
variable {ρ R b peak D e n cap m p z z4 ℓ M : Rat}

omit [Space V] [Space U] in
private theorem spare {q x u : Rat} (pr : 0 < ρ) (pm : 0 ≤ m)
    (hq : 2 ≤ q) (du : u*ρ=(q-1)*x) (low : x ≤ p) :
    m/ρ*(2*u+m/ρ) ≤ 2*((p+m/2)/ρ)*(m/ρ)*(q-1) := by
  have x1 := Rat.mul_le_mul_of_nonneg_left low (show 0 ≤ q-1 by grind)
  have x2 := Rat.mul_le_mul_of_nonneg_right (show 1 ≤ q-1 by grind) pm
  have h : 2*u+m/ρ ≤ 2*((p+m/2)/ρ)*(q-1) := by
    have k : m/2*2=m := Rat.div_mul_cancel (by grind)
    have l : m/ρ*ρ=m := Rat.div_mul_cancel (by grind)
    have a : (p+m/2)/ρ*ρ=(p+m/2) := Rat.div_mul_cancel (by grind)
    have eq1 := congrArg (fun t => t*(q-1)) k
    have eq2 := congrArg (fun t => t*(q-1)) a
    apply canR pr
    grind
  have z : 0 ≤ m/ρ := by
    rw [Rat.div_def]
    exact Rat.mul_nonneg pm (Rat.le_of_lt (Rat.inv_pos.mpr pr))
  have := Rat.mul_le_mul_of_nonneg_left h z
  grind

theorem LineGraph.simple (g : LineGraph G P L W r w F A ρ R b peak D e n cap)
    (c : Chooses F (fun z => W z.1) A f)
    (pm : 0 ≤ m) (pp : 0 ≤ p) (pb : 0 ≤ b) (rad : e + sq peak/4 + b ≤ sq p) :
    perPoint F (fun z => W z.1) A f r ρ m 0 (p+m/2) := by
  intro y u
  obtain ⟨i,j,x,t,d,h⟩ := g.pointData u
  have q : 2 ≤ (deg F A y:Rat) := by
    simpa only [Rat.intCast_ofNat] using Rat.intCast_le_intCast.mpr u.2
  have small := simpleLimit q d.nonneg d.ord h pp pb (Rat.le_trans g.eps.1 g.eps.2) rad
  rw [d.equal u c,Rat.intCast_sub,Rat.intCast_ofNat,Rat.mul_zero,Rat.zero_mul,Rat.add_zero]
  exact spare g.pos pm q d.left small

/-- Transfer any admissible dual price to the ordered debt estimate
for the actual assignment of multiply supported points. -/
theorem LineGraph.lines (g : LineGraph G P L W r w F A ρ R b peak D e n cap)
    (c : Chooses F (fun z => W z.1) A f)
    (pm : 0 < m) (rad : Radius b peak D e n p z z4)
    (rule : lineRule m peak cap p z z4 ℓ M) :
    perPoint F (fun z => W z.1) A f r ρ m ℓ M := by
  intro y u
  obtain ⟨i,j,x,t,d,h⟩ := g.pointData u
  let B := m/ρ
  let q := (deg F A y:Rat)
  let X := fun j : V × U => W j.1
  let E := energyAt F X A y (r*num U) B
  let J := E*ρ/(B*(q-1))
  let a := m/(2*(q-1))
  have hq : 2 ≤ q := by simpa only [Rat.intCast_ofNat] using Rat.intCast_le_intCast.mpr u.2
  have br : q=2 ∨ q=3 ∨ 4 ≤ q := by
    have ww : deg F A y=2 ∨ deg F A y=3 ∨ 4 ≤ deg F A y := by have := u.2; omega
    rcases ww with t|t|t
    · left; unfold q; rw [t,Rat.intCast_ofNat]
    · right; left; unfold q; rw [t,Rat.intCast_ofNat]
    · right; right; simpa only [Rat.intCast_ofNat] using Rat.intCast_le_intCast.mpr t
  have hB : B*ρ=m := Rat.div_mul_cancel (by have := g.pos; grind)
  have pb : 0 < B := by
    unfold B
    rw [Rat.div_def]
    exact Rat.mul_pos pm (Rat.inv_pos.mpr g.pos)
  have ha : a*(2*(q-1))=m := Rat.div_mul_cancel (by grind)
  have den : 0 < B*(q-1) := Rat.mul_pos pb (by grind)
  have hJ : E*ρ=J*(B*(q-1)) := (Rat.div_mul_cancel (by grind)).symm
  obtain ⟨one,two⟩ := d.expenses g.pos g.totalUnit pm u hJ
  have line := selectLine pm br d.nonneg d.ord ha d.limit h rad one two rule
  have bnd := lineToBill g.pos pb hq hB d.left ha hJ line
  rw [d.equal u c]
  simp only [Rat.intCast_sub,Rat.intCast_mul,Rat.intCast_ofNat]
  unfold q E X energyAt at bnd
  rw [Rat.intCast_mul] at bnd
  grind

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.LineGraph.simple
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.LineGraph.lines
