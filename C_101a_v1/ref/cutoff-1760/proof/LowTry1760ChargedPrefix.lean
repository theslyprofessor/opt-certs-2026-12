/- Derived from ChargedPrefix.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760BlockedRate

/-! Preserve the number of points actually assigned at a short cut,
    including the excess over the row deficit. -/
noncomputable section
open Classical Private617 FixGraph.Front.Inversion FixGraph.Front.Replacement
namespace FixGraph.Front.Extension
set_option maxHeartbeats 4300000
set_option maxRecDepth 60000

variable {V : Type} [Space V] {G : Graph V} {P L W : V → Prop}
variable {A H : V → V → Prop} {v : Row} {l : V → Rat} {F : V → V → Rat}
variable {r n prev : Nat} {B u : Rat} {k : V → Int} {x i : V}

theorem Pressure.chargeUpper (a : Pressure G P L W A H r prev n B u v k l F)
    (hr : 1760 ≤ r) (frame : Frame G P (r:Int)) (li : L i) :
    0 ≤ rowDef G P r i ∧ 0 ≤ chargeDown G P A r i ∧
      rowDef G P r i + chargeDown G P A r i ≤ rowDef G P r i*factorL v := by
  have rp : 0 < (r:Rat) := Rat.natCast_pos.mpr (by omega)
  have ip := Rat.le_of_lt (Rat.inv_pos.mpr rp)
  have g := lightGuard a.stop.row
  have d : 0 ≤ rowDef G P r i := by
    rw [rowDef,Rat.div_def]
    exact Rat.mul_nonneg (Rat.intCast_nonneg.mpr
      (Int.sub_nonneg.mpr (frame.limit i (a.stop.sub i li)))) ip
  have h := (assignmentUpper a.removed.toRemoved g ip (a.slots i li) li
    (show rowDef G P r i = _ by rw [rowDef,Rat.div_def]) (a.light i li)).1
  have t := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt g.above) d
  refine ⟨d,(maxBoth 0 _).1,?_⟩
  change rowDef G P r i + (if 0 ≤ addedMass A (r:Rat)⁻¹ i-rowDef G P r i then
    addedMass A (r:Rat)⁻¹ i-rowDef G P r i else 0) ≤ _
  split <;> grind

theorem Pressure.shortCharged (a : Pressure G P L W A H r prev n B u v k l F)
    (hr : 1760 ≤ r) (frame : Frame G P (r:Int)) (li : L i) (wx : demand G W i x)
    (short : (width G P i x:Rat)/(r:Rat) ≤ v.V) :
    let z := (width G P i x:Rat)/(r:Rat)
    let h := (size (through G P W i x):Rat)/(r:Rat)
    let d := rowDef G P r i
    ∀ q : Rat, 0 < 1-z-q → v.a < 2*(q-1/1760)*(1-z-q) →
      (h+d+chargeDown G P A r i)*(1-z-q) ≤ d := by
  intro z h d q pos sp
  have rp : 0 < (r:Rat) := Rat.natCast_pos.mpr (by omega)
  have du : d*(r:Rat) = (((r:Int)-size (sole G P i):Int):Rat) := Rat.div_mul_cancel (by grind)
  have hu : h*(r:Rat) = (size (through G P W i x):Rat) := Rat.div_mul_cancel (by grind)
  have zu : z*(r:Rat) = (width G P i x:Rat) := Rat.div_mul_cancel (by grind)
  have m : (width G P i x:Rat) ≤ v.V*(r:Rat) := by
    rw [←zu]
    exact Rat.mul_le_mul_of_nonneg_right short (Rat.le_of_lt rp)
  have t := a.removed.toRemoved
  obtain ⟨full,count⟩ := t.prefix frame li wx.1 wx.2 m
  have ri : 0 < ((r:Int):Rat) := by rw [Rat.intCast_natCast]; exact rp
  have ei : 1 ≤ (1:Rat)/1760*((r:Int):Rat) := by
    rw [Rat.intCast_natCast]
    have w := Rat.mul_le_mul_of_nonneg_right (invAt1760 hr) (Rat.le_of_lt rp)
    rw [Rat.mul_comm,Rat.mul_inv_cancel _ (by grind)] at w
    exact w
  have ci : (((r:Int)-size (sole G P i):Int):Rat) ≤ v.a*((r:Int):Rat) := by
    rw [Rat.intCast_natCast,←du]
    exact Rat.mul_le_mul_of_nonneg_right (a.light i li) (Rat.le_of_lt rp)
  have capZ := closeBound frame (a.stop.sub i li) ri ei ci pos sp
  rw [Rat.intCast_natCast,zu] at capZ
  have g := Rat.intCast_le_intCast.mpr count
  rw [Rat.intCast_add] at g
  have m1 := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right g (Rat.le_of_lt pos)) capZ
  have add : addedMass A (r:Rat)⁻¹ i*(r:Rat) = (size (A i):Rat) := by
    rw [addedMass,←Rat.div_def,Rat.div_mul_cancel (by grind)]
  have low := (a.slots i li).lower (rowGuards v a.stop.row).2.2.2.1
  have hit : d ≤ addedMass A (r:Rat)⁻¹ i := by
    apply canR rp
    rw [du,add,full]
    exact Rat.intCast_le_intCast.mpr low
  have eq : chargeDown G P A r i = addedMass A (r:Rat)⁻¹ i-d := by
    change (if 0 ≤ addedMass A (r:Rat)⁻¹ i-d then addedMass A (r:Rat)⁻¹ i-d else 0) = _
    rw [if_pos (by grind)]
  apply canR rp
  rw [du,eq,show h+d+(addedMass A (r:Rat)⁻¹ i-d)=addedMass A (r:Rat)⁻¹ i+h by grind,
    Rat.mul_assoc,Rat.mul_comm (1-z-q),←Rat.mul_assoc,Rat.add_mul,add,hu]
  exact m1

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Pressure.chargeUpper
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Pressure.shortCharged
