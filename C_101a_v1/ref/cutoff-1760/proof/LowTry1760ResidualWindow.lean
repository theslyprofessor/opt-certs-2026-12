/- Derived from ResidualWindow.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760UnionExcess
import LowTry1760ZeroLoad
import LowTry1760BalanceW
noncomputable section
open Classical Private617
namespace FixGraph.Front.Replacement
open FixGraph.Front.Inversion
set_option maxHeartbeats 4800000
set_option maxRecDepth 60000

variable {V : Type} [Space V]
variable {G : Graph V} {P L W : V → Prop}

theorem removedUpper {r prev i : Nat} {u B : Rat} {v : Row}
    {A : V → V → Prop} {k : V → Int}
    (hr : 1760 ≤ r)
    (frame : Frame G P (r:Int)) (bound : cap G (allV V) (r:Int))
    (tangent : Tangents G (r:Int))
    (st : Stop G P (r:Int) 1760 prev B v i u L)
    (test : residualTest G r v i u)
    (cb : ∀ i, L i → rowDef G P r i ≤ v.a)
    (t : Removed G P L W A k (v.w*(r:Rat)) (v.V*(r:Rat)))
    (slots : ∀ i, L i → Places ((r:Int)-size (sole G P i)) (k i) (1-v.w-v.p0)) :
    let K := ((v.n+i:Nat):Int)
    let d := ((size W-K*(r:Int):Int):Rat)*(r:Rat)⁻¹
    d < v.x := by
  intro K d
  let eps := 1/(1760:Rat)
  let w := fun i => allowance v eps (rowDef G P r i) (rowDemand G W r i)
  have ok : ZeroGuards v eps := zeroGuards st.row
  have p : 0 ≤ (r:Rat)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (by omega)))
  have low (j : V) (lj : L j) : 0 ≤ w j := by
    apply allowanceNonneg ok
    · rw [rowDef,Rat.div_def]
      exact Rat.mul_nonneg (Rat.intCast_nonneg.mpr
        (Int.sub_nonneg.mpr (frame.limit j (st.sub j lj)))) p
    · rw [rowDemand,Rat.div_def]
      exact Rat.mul_nonneg (Rat.intCast_nonneg.mpr (sz _)) p
  have pm := (rowEndpoints v st.row st.checked).1
  have capped (j : V) (_ : L j) : v.mult*w j ≤ 1 := allowanceCap ok (by grind)
  have paid (j x : V) (lj : L j) (wx : W x) (e : G.adj x j) :
      (size (through G P W j x):Rat)/(r:Rat) ≤
      (size (misses G (sole G P j) x):Rat)/(r:Rat) * w j :=
    prefixRow ok (prefixData hr frame st cb t slots lj wx e)
  have narrow (j : V) (lj : L j) : (bDef G P (r:Int) j:Rat)*(r:Rat)⁻¹ ≤ v.a := by
    rw [←Rat.div_def]
    exact cb j lj
  have money := (positiveTerms ok).2
  have cnt := countRows hr frame st t
  have total := Rat.mul_le_mul_of_nonneg_left cnt money
  have limit : rows L w ≤ (load v eps 0 v.p0).c *
      rows L (fun j => rowDef G P r j + rowDemand G W r j) := by
    rw [←qMul]
    exact qMono fun j _ => (minCaps _ _).2
  exact weightedExcess hr frame bound tangent st test t.heavy (Rat.le_of_lt ok.pos)
    narrow w low capped paid (Rat.le_trans limit total)

def actual (G : Graph V) (P L W : V → Prop) (r : Nat) (v : Row) :=
  ∃ A : V → V → Prop, ∃ k : V → Int,
    Removed G P L W A k (v.w*(r:Rat)) (v.V*(r:Rat)) ∧
      ∀ i, L i → Places ((r:Int)-size (sole G P i)) (k i) (1-v.w-v.p0)

/-- Discharge the first residual enlargement and return the same graph
and assignment for the subsequent extension proof. -/
theorem window {r prev i : Nat} {u B : Rat} {v : Row}
    (hr : 1760 ≤ r) (n : num V = (r:Int)*r+1)
    (frame : Frame G P (r:Int)) (bound : cap G (allV V) (r:Int))
    (tangent : Tangents G (r:Int))
    (st : Stop G P (r:Int) 1760 prev B v i u L)
    (small : (onS L (fun i => (r:Int)-size (sole G P i)):Rat)/(r:Rat) < B)
    (cb : ∀ i, L i → rowDef G P r i ≤ v.a)
    (test : residualTest G r v i u) :
    ∃ W : V → Prop, actual G P L W r v ∧
      let K := ((v.n+i:Nat):Int)
      let d := ((size W-K*(r:Int):Int):Rat)*(r:Rat)⁻¹
      let p := 1/(1-v.w-v.p0)
      let a := min B (1-u+v.x)
      let eta := min (a*(p-1)) ((1-u)*(1-1/p))
      d < v.x ∧ (onS L (fun i => (r:Int)-size (sole G P i)):Rat)/(r:Rat) ≤ a ∧
        1/(r:Rat)-eta ≤ d := by
  obtain ⟨W,A,k,t,s⟩ := stopW hr frame bound st cb
  have d := removedUpper hr frame bound tangent st test cb t s
  exact ⟨W,⟨A,k,t,s⟩,d,lowWindow hr n frame st t s small v.x (Rat.le_of_lt d)⟩

end FixGraph.Front.Replacement
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.removedUpper
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.window
