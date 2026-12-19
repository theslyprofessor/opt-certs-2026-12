/- Derived from SlotAssigned.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760SlotEndpoints
noncomputable section
open Classical Private617
namespace FixGraph.Front.Extension
open Replacement Inversion
set_option maxHeartbeats 5700000
set_option maxRecDepth 68000

variable {v : Row} {i : Nat} {B u K z E pay : Rat}

theorem assignedChecked (ok : fixed v 1760 i B u = true) :
    let K : Rat := ((v.n+i:Nat):Int)
    assignedTests v B u K v.s ∧ assignedTests v B u K (v.V+v.a*factorL v) := by
  intro K
  have raw := finalChecks ok
  exact ⟨readAtSound raw.2.2.2.2.2.1,readAtSound raw.2.2.2.2.2.2⟩

def mainUpper (v : Row) (B u K z : Rat) :=
  mainHeavy v B u K z (max z (baseMass v B u K-z)) (z-singleCost v B u K)

theorem heavyChecked (ok : fixed v 1760 i B u = true) :
    let K : Rat := ((v.n+i:Nat):Int)
    let e := (1:Rat)/1760
    let b := baseMass v B u K
    let h := singleHi v B u K
    let D := singleCost v B u K
    let η := margin v B u K
    mainHeavy v B u K v.s (b-v.s) (v.s-D+η) ∧
    mainHeavy v B u K v.s (b-v.s+η/(2*v.s-e)) (v.s-D) ∧
    mainUpper v B u K (b/2) ∧
    mainUpper v B u K (min h (highCorner v e h)) ∧
    mainUpper v B u K h := by
  intro K e b h D η
  have raw := finalChecks ok
  exact ⟨heavyAtSound raw.1,heavyAtSound raw.2.1,
    heavyAtSound raw.2.2.1,heavyAtSound raw.2.2.2.1,heavyAtSound raw.2.2.2.2.1⟩

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.assignedChecked
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.heavyChecked
