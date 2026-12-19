/- Derived from TouchReal.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760CostBridge
import LowTry1760TouchReady
noncomputable section
open Classical Private617
namespace FixGraph.Front.Extension
open Replacement Inversion
set_option maxHeartbeats 7400000
set_option maxRecDepth 66000
variable {V : Type} [Space V] {G : Graph V} {P L W : V → Prop} {r prev i : Nat}
variable {u B : Rat} {v : Row} {k : V → Int} {l : V → Rat} {A H : V → V → Prop}
variable {F : V → V → Rat}

def touchBeta (v : Row) (B u K : Rat) :=
  refinePrice v v.mult (1/1760) u K (tighterX v B u K) (margin v B u K) (room v B u K)/(v.mult-1)

theorem Pressure.lightPrice (a : Pressure G P L W A H r prev i B u v k l F)
    (hr : 1760 ≤ r) (frame : Frame G P (r:Int)) (tg : Tangents G (r:Int)) :
    let K := ((v.n+i:Nat):Int)
    LightPrice G P L (heavyLabels P L) W H (r:Int) (r:Rat)⁻¹
      (Replacement.budget v B u K) (1/1760) (margin v B u K) (lastX v B u K)
      (touchBeta v B u K) v.a (sq v.a+1/1760) := by
  intro K
  let ρ := (r:Rat)⁻¹
  have rp : 0 < (r:Rat) := Rat.natCast_pos.mpr (by omega)
  have p := Rat.le_of_lt (Rat.inv_pos.mpr rp)
  have ur : ((r:Int):Rat)*ρ=1 := by
    rw [Rat.intCast_natCast]
    exact Rat.mul_inv_cancel _ (by grind)
  have label : size (heavyLabels P L) = K := by
    rw [labelSize frame a.stop.sub,a.stop.count]
    unfold K
    omega
  obtain ⟨_,_,_,_,n,_⟩ := rowEndpoints v a.stop.row a.stop.checked
  obtain ⟨_,pg,dg,dx⟩ := a.roomPos hr frame
  have dc := a.prices.1
  refine ⟨frame,tg,a.removed.heavy,labelCut a.stop.sub,a.opt.split,?_,?_,
    ur,⟨p,invAt1760 hr⟩,?_,?_,pg,a.lastNN,
    Rat.le_of_lt (lightGuard a.stop.row).pa,?_,?_,?_,Rat.le_refl⟩
  · rw [label]; unfold K; omega
  · rw [label]; unfold K; have := a.stop.limit; omega
  · let z := (debtIn G (heavyLabels P L) H:Rat)*ρ*ρ
    have t : z/2*2=z := Rat.div_mul_cancel (by grind)
    change z/2 ≤ Replacement.budget v B u K at dc
    change z ≤ 2*Replacement.budget v B u K
    grind
  · rw [label]
    exact a.prices.2.2.1
  · rw [label]
    exact dg
  · rw [label]
    exact dx
  intro j lj
  have cb := a.light j lj
  rw [rowDef,Rat.div_def] at cb
  exact ⟨Rat.mul_nonneg (Rat.intCast_nonneg.mpr (Int.sub_nonneg.mpr
      (frame.limit j (a.stop.sub j lj)))) p,cb⟩

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Pressure.lightPrice
