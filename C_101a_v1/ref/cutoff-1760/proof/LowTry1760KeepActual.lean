/- Derived from KeepActual.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import SquareCosts
import LowTry1760FirstTwo
import LowTry1760EnergyBudget

noncomputable section
open Classical
namespace FixGraph.Front.Inversion
open FixGraph.Front.Replacement
set_option maxHeartbeats 4000000
variable {V : Type} [Space V]
variable {G : Graph V} {W P : V → Prop} {y : V}

private theorem sumSups (G : Graph V) (P : V → Prop) (y : V) (f : V → Int) :
    onS (sups G P y) f = onS P (fun i => f i * I (G.adj y i)) := by
  apply eq
  intro i
  unfold sups
  rw [both]
  grind

private theorem squareCap (G : Graph V) (W P : V → Prop) (r : Int) (y : V) :
    rows (sups G P y) (fun i => ((r:Rat)-(size (home G W P i):Rat)) *
                       ((r:Rat)-(size (home G W P i):Rat))) ≤ (squares G W P r:Rat) := by
  let d := fun i => r-size (home G W P i)
  have le : onS (sups G P y) (fun i => d i*d i) ≤ squares G W P r := by
    apply mono
    intro i
    by_cases a : sups G P y i
    · rw [pos a,pos a.1]
      exact Int.le_refl _
    · rw [neg a,Int.zero_mul]
      apply Int.mul_nonneg (nn _)
      by_cases b : 0 ≤ d i
      · exact Int.mul_nonneg b b
      have l : 0 ≤ -d i := by omega
      have := Int.mul_nonneg l l
      grind
  have h := Rat.intCast_le_intCast.mpr le
  rw [←qCast] at h
  simp only [d,Rat.intCast_mul,Rat.intCast_sub] at h
  exact h

/-- Pointwise charge lower bound on an actual vertex and any retained
support set. Widths and A use counts, epsilon does not enter. -/
theorem keepActual (m : multi G W P y) {K : V → Prop}
    (keep : ∀ i, K i → sups G P y i)
    (r : Int) (a g : Rat) (pa : 0 ≤ a)
    (bound : (deg G P y:Rat)*(r:Rat)-(supportSize G W P y:Rat) ≤ g) :
    let q := (deg G P y:Rat)
    let k := (size K:Rat)
    let x := q-1
    let p := max 0 (a*(q+k)-2*x*g)
    let Q := (squares G W P r:Rat)
    let kept := (onS K (fun i => size (missed G W P y i)):Rat)
    p*p + q*(4*x*a*((q+k-2)*(r:Rat)-kept)-(q+3*k)*a*a) ≤
      q*4*x*(x*Q + a*(2*(supportSize G W P y:Rat)-2*(r:Rat)-(supportLoss G W P y:Rat))) := by
  let S := sups G P y
  let u := fun i => (size (home G W P i):Rat)
  let z := fun i => (size (missed G W P y i):Rat)
  have count : size S=deg G P y := (degSize G P y).symm
  have qp : 2 ≤ (size S:Rat) := by
    rw [count]
    simpa only [Rat.intCast_ofNat] using Rat.intCast_le_intCast.mpr m.2
  have lo (i : V) (_ : S i) : z i ≤ u i := by
    apply Rat.intCast_le_intCast.mpr
    exact sizeMono fun _ p => p.1
  have sc : rows S u = (supportSize G W P y:Rat) := by
    unfold u S
    rw [qCast,sumSups] <;> rfl
  have sm : rows S z = (supportLoss G W P y:Rat) := by
    unfold z S
    rw [qCast,sumSups] <;> rfl
  have budget : rows S (fun i => (r:Rat)-u i) ≤ g := by
    rw [qSub,qConst,count,sc]
    exact bound
  have t := keepLists keep u z lo pa qp budget (squareCap G W P r y)
  have km : rows K z = (onS K (fun i => size (missed G W P y i)):Rat) := qCast _ _
  unfold S at sc sm count
  rw [sc,sm,km,count] at t
  exact t

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.keepActual
