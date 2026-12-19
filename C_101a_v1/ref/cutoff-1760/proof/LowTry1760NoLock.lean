/- Derived from NoLock.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760AssignedReduction
import LowTry1760HeavySingleton

/-! A locked row forces a deficiency. A pair cannot supply it.
The assigned and heavy parts each exclude a singleton. -/
noncomputable section
open Classical Private617
namespace FixGraph.Front.Extension
open Replacement Inversion
set_option maxHeartbeats 4500000
set_option maxRecDepth 64000


theorem noLock {V : Type} [Space V] {G : Graph V} {P : V → Prop} {r : Nat}
    (hr : 1760 ≤ r) (nv : num V = (r:Int)*r+1)
    (frame : Frame G P (r:Int)) (bound : cap G (allV V) (r:Int))
    (tg : Tangents G (r:Int)) {plan : List (List Row)}
    (lock : locked G P r plan) : False := by
  obtain ⟨_,L,W,A,H,prev,i,B,u,v,k,l,F,_,_,a⟩ := pressureOfLock hr nv frame lock
  obtain ⟨j,x,need,hj,hx,far,bad⟩ := a.afterAssigned hr nv frame tg bound
  exact a.heavySingleton hr nv frame bound tg need hj ⟨hx,bad⟩ far


end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.noLock
