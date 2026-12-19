/- Derived from CountRows.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760CountW
import RatRows

noncomputable section
open Classical Private617
namespace FixGraph.Front.Inversion
open FixGraph.Front.Replacement
set_option maxHeartbeats 3600000
set_option maxRecDepth 60000

variable {V : Type} [Space V]
variable {G : Graph V} {P L W : V → Prop}
variable {A : V → V → Prop} {k : V → Int} {w z : Rat}

/-- Normalization bridge to the rational load-sum layer. -/
theorem countRows {r R prev j : Nat} {u tail : Rat} {v : Row}
    (hr : R ≤ r) (frame : Frame G P (r:Int))
    (st : Stop G P (r:Int) R prev tail v j u L)
    (t : Removed G P L W A k w z) :
    let K := ((v.n+j:Nat):Int)
    let d := ((size W-K*(r:Int):Int):Rat)*(r:Rat)⁻¹
    rows L (fun i => rowDef G P r i + rowDemand G W r i) ≤ 1+d-u := by
  intro K d
  apply Rat.le_trans _ (sumBound hr frame st t)
  have b : rows L (fun i => rowDef G P r i + rowDemand G W r i) =
      (onS L (fun i => (r:Int)-size (sole G P i)+size (demand G W i)):Rat)/(r:Rat) := by
    rw [Rat.div_def,←qCast,←qRight]
    apply qEq
    intro i _
    unfold rowDef rowDemand
    rw [Rat.intCast_add,Rat.add_mul,Rat.div_def,Rat.div_def]
  rw [b]
  exact Rat.le_refl

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.countRows
