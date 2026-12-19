/- Derived from AssignedReduction.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760AssignedResolve
import LowTry1760SlotResolve

/-! Eliminate both the prescribed pair and the assigned singleton from
    the same global fallback. The remaining branch has a known member
    of a heavy part with deficient credit. -/
noncomputable section
open Classical Private617 FixGraph.Front.Inversion FixGraph.Front.Replacement
namespace FixGraph.Front.Extension
set_option maxHeartbeats 6200000
set_option maxRecDepth 68000

variable {V : Type} [Space V] {G : Graph V} {P L W : V → Prop}
variable {A H : V → V → Prop} {v : Row} {l : V → Rat} {F : V → V → Rat}
variable {n i prev : Nat} {B u : Rat} {k : V → Int}

theorem Pressure.afterAssigned (a : Pressure G P L W A H n prev i B u v k l F)
    (hr : 1760 ≤ n) (nv : num V = (n:Int)*n+1)
    (frame : Frame G P (n:Int)) (tg : Tangents G (n:Int))
    (bound : cap G (allV V) (n:Int)) :
    ∃ j x, Needed G P L (fun t => t=x) P (n:Int) ∧ heavyLabels P L j ∧
      H j x ∧ v.s ≤ missed G (H j) (n:Rat)⁻¹ x ∧
      collected P F x < missed G (H j) (n:Rat)⁻¹ x := by
  obtain ⟨X,Q,need,c⟩ := a.wanted frame
  rcases c with ⟨j,x,pj,xx,qq,hx,lo⟩|⟨j,x,y,pj,xx,qq,hx,hy,no,_,_,bad⟩
  · subst X
    subst Q
    by_cases lj : L j
    · simp only [deficient,primary,if_pos lj] at hx lo
      exact False.elim (a.assignedImpossible hr nv frame tg bound need lj hx.1 rfl lo hx.2)
    simp only [deficient,primary,if_neg lj] at hx lo
    exact ⟨j,x,need,⟨pj,lj⟩,hx.1,lo,hx.2⟩
  subst X
  subst Q
  exact False.elim (a.pairImpossible hr nv frame tg bound need pj hx.1 hy.1 no bad
    (fun _ t => t.2))

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Pressure.afterAssigned
