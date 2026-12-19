/- Derived from RemnantOrigin.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760RemnantConvex

noncomputable section
open Classical Private617 FixGraph.Front.Replacement
namespace FixGraph.Front.Extension
set_option maxHeartbeats 3600000

theorem remnantZero {v : Row} {e j p : Rat}
    (g : LightGuard v e) (pe : 0 ≤ e) (top : 2*v.l < v.V) :
    remnant v e j p 0=0 := by
  have up : lower v e ≤ highDiscount v e := by
    have good := g.high
    have h := Rat.mul_nonneg (Rat.le_of_lt g.pa) (show 0 ≤ v.V-2*lower v e by grind)
    have q := g.pQ
    have eq : v.a*(v.V-2*lower v e)/v.Q*v.Q=v.a*(v.V-2*lower v e) :=
      Rat.div_mul_cancel (by grind)
    have nn : 0 ≤ v.a*(v.V-2*lower v e)/v.Q := canR q (by grind)
    exact leMinCaps g.high (by grind)
  have first : upperFull v e j p 0 = 0 := by
    have r := g.pFull
    unfold upperFull
    rw [Rat.max_def,if_neg (by grind),Rat.mul_zero]
  have disc (b : Rat) (lo : lower v e ≤ b) : upperDisc v e j p 0 b = 0 := by
    have r := g.pDisc
    unfold upperDisc
    rw [Rat.max_def,if_neg (by grind),Rat.mul_zero]
  rw [remnantEq]
  simp only [lightPrice,first,disc _ Rat.le_refl,disc _ up,
    Rat.zero_mul,Rat.mul_zero,show max (0:Rat) 0=0 by decide +kernel,ite_self,
    Rat.div_def,Rat.zero_add]

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.remnantZero
