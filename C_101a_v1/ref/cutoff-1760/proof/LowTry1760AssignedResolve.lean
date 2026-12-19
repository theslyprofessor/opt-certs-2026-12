/- Derived from AssignedResolve.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760AssignedApply
import LowTry1760SlotAssigned

noncomputable section
open Classical Private617 FixGraph.Front.Inversion FixGraph.Front.Replacement
namespace FixGraph.Front.Extension
set_option maxHeartbeats 3300000
set_option maxRecDepth 68000

variable {V : Type} [Space V] {G : Graph V} {P L W : V → Prop}
variable {A H : V → V → Prop} {v : Row} {l : V → Rat} {F : V → V → Rat}
variable {n i prev : Nat} {B u z : Rat} {k : V → Int} {x j : V}

/-- Endpoint tests are extracted from the accepted row of this pressure. -/
theorem Pressure.assignedImpossible (a : Pressure G P L W A H n prev i B u v k l F)
    (hr : 1760 ≤ n) (nv : num V = (n:Int)*n+1)
    (frame : Frame G P (n:Int)) (tg : Tangents G (n:Int))
    (bound : cap G (allV V) (n:Int))
    (need : Needed G P L (fun t => t=x) P (n:Int))
    (lj : L j) (mem : lightPart G P A j x)
    (own : z=missed G (lightPart G P A j) (n:Rat)⁻¹ x)
    (low : v.s ≤ z) (bad : collected P F x < z) : False :=
  a.assignedWith hr nv frame tg bound need lj mem own low bad (assignedChecked a.stop.checked)

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Pressure.assignedImpossible
