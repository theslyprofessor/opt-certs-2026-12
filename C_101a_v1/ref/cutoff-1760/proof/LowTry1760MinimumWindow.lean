/- Derived from MinimumWindow.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760MarkedPrices
import LowTry1760ResidualWindow

noncomputable section
open Classical Private617
namespace FixGraph.Front.Inversion
open FixGraph.Front.Replacement
set_option maxHeartbeats 4800000
set_option maxRecDepth 60000
variable {V : Type} [Space V] {G : Graph V} {P L W : V → Prop}

/-- The same W produced by window has an actual heavy partition.
Both estimates use the stopped row and its measured excess d. -/
theorem minimumWindow {r prev i : Nat} {u B : Rat} {v : Row}
    (hr : 1760 ≤ r)
    (frame : Frame G P (r:Int)) (bound : cap G (allV V) (r:Int))
    (tangent : Tangents G (r:Int))
    (st : Stop G P (r:Int) 1760 prev B v i u L)
    (cb : ∀ i, L i → rowDef G P r i ≤ v.a)
    (act : actual G P L W r v) :
    let K := ((v.n+i:Nat):Int)
    let ρ := (r:Rat)⁻¹
    let d := ((size W-K*(r:Int):Int):Rat)*ρ
    let T := heavyLabels P L
    ∃ H, LeastDebt G W T H ∧
      (debtIn G T H:Rat)*ρ*ρ ≤ err v 2 (1/1760) u (K:Rat) d ∧
      (v.mult-1)*((beta G W (r:Int) K:Rat)*ρ*ρ) ≤ err v v.mult (1/1760) u (K:Rat) d := by
  intro K ρ d T
  obtain ⟨A,k,t,slots⟩ := act
  let eps := 1/(1760:Rat)
  let w := fun i => allowance v eps (rowDef G P r i) (rowDemand G W r i)
  have ok : ZeroGuards v eps := zeroGuards st.row
  have rp : 0 < (r:Rat) := Rat.natCast_pos.mpr (by omega)
  have p : 0 ≤ ρ := Rat.le_of_lt (Rat.inv_pos.mpr rp)
  have low (j : V) (lj : L j) : 0 ≤ w j := by
    apply allowanceNonneg ok
    · rw [rowDef,Rat.div_def]
      exact Rat.mul_nonneg (Rat.intCast_nonneg.mpr
        (Int.sub_nonneg.mpr (frame.limit j (st.sub j lj)))) p
    · rw [rowDemand,Rat.div_def]
      exact Rat.mul_nonneg (Rat.intCast_nonneg.mpr (sz _)) p
  have f := rowEndpoints v st.row st.checked
  have capW (j : V) (_ : L j) : v.mult*w j ≤ 1 :=
    allowanceCap ok (by have := f.1; grind)
  have paid (j x : V) (lj : L j) (wx : W x) (e : G.adj x j) :
      (size (through G P W j x):Rat)/(r:Rat) ≤
      (size (misses G (sole G P j) x):Rat)/(r:Rat) * w j :=
    prefixRow ok (prefixData hr frame st cb t slots lj wx e)
  have narrow (j : V) (lj : L j) : (bDef G P (r:Int) j:Rat)*ρ ≤ v.a := by
    unfold ρ
    rw [←Rat.div_def]
    exact cb j lj
  have total := Rat.mul_le_mul_of_nonneg_left (countRows hr frame st t) (positiveTerms ok).2
  have limit : rows L w ≤ (load v eps 0 v.p0).c *
      rows L (fun j => rowDef G P r j + rowDemand G W r j) := by
    rw [←qMul]
    exact qMono fun j _ => (minCaps _ _).2
  have unit : ((r:Int):Rat)*ρ=1 := by
    rw [Rat.intCast_natCast]
    exact Rat.mul_inv_cancel _ (by grind)
  have hk : 2 ≤ K := by have := f.2.2.2.2.1; unfold K; omega
  have count : K=(r:Int)-size L := by have := st.count; unfold K; omega
  obtain ⟨s,legal,capS,price⟩ := pricedGraph frame bound st.sub t.heavy low rp paid
  have good : budgeted G P L W w r s := ⟨legal,capS,price⟩
  exact markedPrices frame tangent st.sub t.heavy low good hk count unit p (invAt1760 hr)
    v (Rat.le_of_lt ok.pos) f.1 narrow capW (Rat.le_trans limit total)

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.minimumWindow
