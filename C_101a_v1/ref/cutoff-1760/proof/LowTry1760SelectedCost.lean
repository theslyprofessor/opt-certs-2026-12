/- Derived from SelectedCost.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760PointData
import LowTry1760RawExpense
noncomputable section
open Classical
namespace FixGraph.Front.Inversion
set_option maxHeartbeats 4400000
set_option maxRecDepth 60000

variable {V : Type} [Space V]
variable {G : Graph V} {W A : V → Prop} {y i j : V} {N : Int}
variable {ρ x t peak cap m J : Rat}

def energyAt (G : Graph V) (W A : V → Prop) (y : V) (N : Int) (B : Rat) :=
  ((deg G A y:Rat)-1)*(squares G W A N:Rat)+
    B*(2*(supportSize G W A y:Rat)-2*(N:Rat)-(supportLoss G W A y:Rat))

/-- The same two labels that realize the product estimate support the
two different retained-list square completions in the energy bound. -/
theorem Selected.expenses (a : Selected G W A y i j N ρ x t peak cap)
    (r : 0 < ρ) (norm : (N:Rat)*ρ=1) (p : 0 < m)
    (u : multi G W A y)
    (eqn : energyAt G W A y N (m/ρ)*ρ=J*(m/ρ*((deg G A y:Rat)-1))) :
    chargeFloor (deg G A y:Rat) 1 m peak x J ∧
    chargeFloor (deg G A y:Rat) 2 m peak (x+t) J := by
  let K := fun l => l=i
  let H := fun l => K l ∨ l=j
  let d := fun l => size (missed G W A y l)
  have s (l : V) (h : K l) : sups G A y l := (show l=i from h).symm ▸ a.s
  have b (l : V) (h : H l) : sups G A y l := by
    rcases h with h|h
    · exact s l h
    · exact h.symm ▸ a.f
  have nj : ¬K j := Ne.symm a.ne
  have k : size K = 1 := sing i
  have w : size H = 2 := by
    have c : size H=size K+1 := addPoint K j nj
    omega
  have one : (size K:Rat)=1 := by rw [k,Rat.intCast_ofNat]
  have two : (size H:Rat)=2 := by rw [w,Rat.intCast_ofNat]
  have pay : 0 ≤ m/ρ := by
    rw [Rat.div_def]
    exact Rat.le_of_lt (Rat.mul_pos p (Rat.inv_pos.mpr r))
  have hA : m/ρ*ρ=m := Rat.div_mul_cancel (by grind)
  have hG : peak/ρ*ρ=peak := Rat.div_mul_cancel (by grind)
  have left : (onS K d:Rat)*ρ=((deg G A y:Rat)-1)*x := by
    unfold K
    rw [onOne]
    exact a.left
  have both : (onS H d:Rat)*ρ=((deg G A y:Rat)-1)*(x+t) := by
    unfold H
    rw [cut (plusOne nj),onOne j d,Rat.intCast_add]
    have right : (d j:Rat)*ρ=((deg G A y:Rat)-1)*t := a.right
    grind
  constructor
  · rw [←one]
    exact scaleCharge r norm hA hG left eqn (keepActual u s N (m/ρ) (peak/ρ) pay a.gap)
  · rw [←two]
    exact scaleCharge r norm hA hG both eqn (keepActual u b N (m/ρ) (peak/ρ) pay a.gap)

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.Selected.expenses
