/- Derived from TightGraph.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760ResidualWindow
import LowTry1760TightLoad
import LowTry1760Subunion
noncomputable section
open Classical Private617
namespace FixGraph.Front.Replacement
open FixGraph.Front.Inversion
set_option maxHeartbeats 4600000
set_option maxRecDepth 60000

variable {V : Type} [Space V]
variable {G : Graph V} {P L W : V → Prop}
variable {r prev i : Nat} {u B A x : Rat} {v : Row}

def copyWindow (G : Graph V) (P L W : V → Prop) (r : Nat) (v : Row) (u A x : Rat) :=
  let H := load v (1/1760) 0 v.p0
  let q := Qload H (1+x-u) A
  ∃ (w : V → Rat) (N : Nat) (F : Graph (V × Fin N)), 0 < num (Fin N) ∧
    (∀ i, L i → 0 ≤ w i) ∧ (∀ i, L i → v.mult*w i ≤ 1) ∧
    rows L w ≤ q ∧
    deficit G P L (r:Int) w * (r:Rat)⁻¹ ≤ min (v.a*q) (H.cap*A) ∧
    (∀ x y : V × Fin N, G.adj x.1 y.1 → F.adj x y) ∧
    cap F (fun z => W z.1) ((r:Int)-size L) ∧ subunion G P L W (r:Int) w F

/-- Transfer the tighter aggregate and weighted deficit bounds on the
same graph constructed for the entire family of priced subunions. -/
theorem tightGraph (hr : 1760 ≤ r)
    (frame : Frame G P (r:Int)) (bound : cap G (allV V) (r:Int))
    (tangent : Tangents G (r:Int))
    (st : Stop G P (r:Int) 1760 prev B v i u L)
    (cb : ∀ i, L i → rowDef G P r i ≤ v.a)
    (orig : actual G P L W r v)
    (small : (onS L (fun i => (r:Int)-size (sole G P i)):Rat)/(r:Rat) ≤ A)
    (excess : ((size W-((v.n+i:Nat):Int)*(r:Int):Int):Rat)*(r:Rat)⁻¹ ≤ x) :
    copyWindow G P L W r v u A x := by
  obtain ⟨D,k,t,s⟩ := orig
  let eps := 1/(1760:Rat)
  let w := fun j => tight v eps (rowDef G P r j) (rowDemand G W r j)
  have ok : ZeroGuards v eps := zeroGuards st.row
  have rp : 0 < (r:Rat) := Rat.natCast_pos.mpr (by omega)
  have p := Rat.le_of_lt (Rat.inv_pos.mpr rp)
  have debit (j : V) (lj : L j) : 0 ≤ rowDef G P r j := by
    rw [rowDef,Rat.div_def]
    exact Rat.mul_nonneg (Rat.intCast_nonneg.mpr
      (Int.sub_nonneg.mpr (frame.limit j (st.sub j lj)))) p
  have wants (j : V) (_ : L j) : 0 ≤ rowDemand G W r j := by
    rw [rowDemand,Rat.div_def]
    exact Rat.mul_nonneg (Rat.intCast_nonneg.mpr (sz _)) p
  have low (j : V) (lj : L j) : 0 ≤ w j := tightNonneg ok (debit j lj) (wants j lj)
  have pm := (rowEndpoints v st.row st.checked).1
  have capped (j : V) (_ : L j) : v.mult*w j ≤ 1 :=
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (tightCap _ _ _ _) (by grind))
      (Rat.le_of_lt ok.scaled)
  have paid (j x : V) (lj : L j) (wx : W x) (e : G.adj x j) :
      (size (through G P W j x):Rat)/(r:Rat) ≤
      (size (misses G (sole G P j) x):Rat)/(r:Rat) * w j :=
    tightPrefix ok (prefixData hr frame st cb t s lj wx e)
  have budget : rows L (rowDef G P r) ≤ A := by
    rw [Rat.div_def,←qCast,←qRight] at small
    unfold rowDef
    simp only [Rat.div_def]
    exact small
  have account : rows L (fun j => rowDef G P r j + rowDemand G W r j) ≤ 1+x-u := by
    have cnt := countRows hr frame st t
    dsimp only at cnt
    exact Rat.le_trans cnt (by grind)
  obtain ⟨N,F,n,e,c,rates⟩ := linkedGraph frame bound tangent st.sub t.heavy low rp paid
  refine ⟨w,N,F,n,low,capped,tightSum ok account budget,?_,e,c,rates⟩
  have mom := tightMoment ok debit wants cb account budget
  rw [deficit,←qRight]
  apply Rat.le_trans _ mom
  apply qMono
  intro j _
  rw [Rat.mul_assoc,←Rat.div_def]
  exact Rat.le_refl

end FixGraph.Front.Replacement
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.tightGraph
