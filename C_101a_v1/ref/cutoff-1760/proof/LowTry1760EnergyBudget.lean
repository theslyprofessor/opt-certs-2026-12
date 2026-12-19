/- Derived from EnergyBudget.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760PivotEnergy
import FullDegree

noncomputable section
open Classical
namespace FixGraph.Front.Inversion
set_option maxHeartbeats 3200000
variable {V : Type} [Space V]
variable {G : Graph V} {W P : V → Prop}

/-- Incidences above the first can be summed on Z alone. -/
theorem overMulti (h : Best G W P) :
    over G W P = onS (multi G W P) (fun y => deg G P y - 1) := by
  have home0 (i : V) (pi : P i) :
      onS (home G W P i) (fun y => deg G P y - 1) = 0 := by
    have a : onS (home G W P i) (fun y => deg G P y - 1) =
        onS (home G W P i) (fun _ => 0) := by
      apply onEq
      intro y py
      have low : 1 ≤ deg G P y := by
        rw [degSize]
        have := single (fun j => nn (P j ∧ G.adj y j)) i
        rw [pos ⟨pi,py.2.1⟩] at this
        exact this
      have hi := alone py.2
      omega
    rw [a,onConst,Int.mul_zero]
  unfold over
  rw [partSum h,onEq (g:=fun _ => 0) home0,onConst,Int.mul_zero,Int.zero_add]

def squares (G : Graph V) (W P : V → Prop) (r : Int) :=
  onS P (fun i => (r-size (home G W P i))*(r-size (home G W P i)))

theorem squaresNN (G : Graph V) (W P : V → Prop) (r : Int) :
    0 ≤ squares G W P r := by
  have sq (a : Int) : 0 ≤ a*a := by
    by_cases p : 0 ≤ a
    · exact Int.mul_nonneg p p
    · have b : 0 ≤ -a := by omega
      have := Int.mul_nonneg b b
      grind
  exact nonneg fun _ => Int.mul_nonneg (nn _) (sq _)

/-- Integral P1 without division and with full squared mass allocated
to each multiply-covered point before any local relaxation. -/
theorem energyBudget (h : Best G W P) (r A : Int) (p : 0 ≤ A) (l : over G W P ≤ A) :
    let Q := squares G W P r
    let Z := multi G W P
    onS Z (fun y => Q*(deg G P y-1) + A*(2*supportSize G W P y - 2*r -
      supportLoss G W P y)) + A*vol G Z ≤
      A*(vol G W + size P*r*r - 2*r*size W) := by
  intro Q Z
  have b := Int.mul_le_mul_of_nonneg_left (pivotEnergy h r) p
  have q := Int.mul_le_mul_of_nonneg_left l (squaresNN G W P r)
  rw [overMulti h] at q
  rw [onAdd,onMul,onMul]
  unfold Q Z squares at *
  grind

/-- Supplied with a cap (e.g. after freezing), this produces rather
than assumes a pivot set satisfying the global and pointwise bounds. -/
theorem bestEnergy (G : Graph V) (W : V → Prop) (k r : Int) (hr : 1 ≤ r)
    (a : cap G W k) :
    let E := vol G W + k*r*r - 2*r*size W
    E < r*r →
    ∃ P, Best G W P ∧ size P=k ∧ Fits r E (over G W P) ∧
      (10*E < 3*r*r → 10*r*r*r*over G W P ≤ 10*r*r*E + 3*E*E) ∧
      ∀ A : Int, over G W P ≤ A →
      let Q := squares G W P r
      let Z := multi G W P
      onS Z (fun y => Q*(deg G P y-1) + A*(2*supportSize G W P y - 2*r -
        supportLoss G W P y)) + A*vol G Z ≤ A*E := by
  intro E low
  obtain ⟨P,b,s,f,d⟩ := fullDegree G W k hr a E rfl low
  refine ⟨P,b,s,f,d,?_⟩
  intro A h
  have p := overNN G W P b
  have t := energyBudget b r A (by omega) h
  rw [s] at t
  exact t

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.bestEnergy
