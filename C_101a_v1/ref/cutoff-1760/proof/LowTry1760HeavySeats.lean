/- Derived from HeavySeats.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760PriceReal
import LowTry1760SlotPlan
import LowTry1760OneShare

noncomputable section
open Classical Private617
namespace FixGraph.Front.Extension
open Replacement Inversion
set_option maxHeartbeats 4600000
set_option maxRecDepth 64000

variable {V : Type} [Space V] {G : Graph V} {P L W : V → Prop}
variable {A H : V → V → Prop} {v : Row} {l : V → Rat} {F : V → V → Rat}
variable {r i prev : Nat} {B u z : Rat} {k : V → Int} {x j : V}

theorem Pressure.singleSeats (a : Pressure G P L W A H r prev i B u v k l F)
    (hr : 1760 ≤ r) (frame : Frame G P (r:Int)) :
    let K := ((v.n+i:Nat):Int)
    let h := max 0 (-widthDelta W r K)
    0 ≤ h ∧ h ≤ margin v B u K ∧ h ≤ singleCost v B u K ∧
    rows (heavyLabels P L) (surplus G H (r:Rat)⁻¹) ≤ Replacement.budget v B u K + h := by
  intro K h
  have p := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (show 0 < r by omega)))
  have q := invAt1760 hr
  obtain ⟨_,nn,low,_⟩ := a.roomPos hr frame
  have pair : 0 ≤ h ∧ -widthDelta W r K ≤ h := maxBoth 0 _
  have top : h ≤ margin v B u K := by
    unfold h
    rw [Rat.max_def]
    split <;> grind
  refine ⟨pair.1,top,Rat.le_trans top (remaining a.stop.checked).2.2.1,?_⟩
  apply Rat.le_trans a.balance.aggregate
  have high := Rat.mul_le_mul_of_nonneg_left pair.2 (show 0 ≤ 1-(r:Rat)⁻¹ by grind)
  have low' := Rat.mul_nonneg p pair.1
  unfold widthDelta at high
  grind

theorem Pressure.heavyAbove (a : Pressure G P L W A H r prev i B u v k l F)
    (hj : heavyLabels P L j) (hx : H j x)
    (limit : collected P F x ≤ z) (far : v.s ≤ z)
    (b : V) (tb : heavyLabels P L b) (ne : b≠j) :
    let ρ := (r:Rat)⁻¹
    1-z-(1/1760)/2-surplus G H ρ b/(2*v.s-1/1760) ≤ missed G (H b) ρ x := by
  intro ρ
  have out : ¬H b x := fun t => ne (a.opt.split.unique tb hj t hx)
  have pay := a.ledger.heavy b tb
  unfold heavyEarned at pay
  dsimp only at pay
  exact heavySingle (γ:=heavyShift G H ρ (1/1760) v.s b) rfl pay.toEarned out far
    (Rat.le_trans (a.ledger.singleCap tb.1 x) limit)

theorem Pressure.heavyFloor (a : Pressure G P L W A H r prev i B u v k l F)
    (hr : 1760 ≤ r) (hj : heavyLabels P L j) (hx : H j x)
    (own : z=missed G (H j) (r:Rat)⁻¹ x)
    (b : V) (tb : heavyLabels P L b) :
    z ≤ missed G (H b) (r:Rat)⁻¹ x := by
  rw [own]
  exact stableMiss a.opt
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (show 0 < r by omega)))) hj tb hx

theorem Pressure.singleCeiling (a : Pressure G P L W A H r prev i B u v k l F)
    (hr : 1760 ≤ r) (frame : Frame G P (r:Int))
    (hj : heavyLabels P L j) (x : V) :
    let K := ((v.n+i:Nat):Int)
    missed G (H j) (r:Rat)⁻¹ x ≤ singleHi v B u K := by
  intro K
  have p := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (show 0 < r by omega)))
  have r0 := a.roomPos hr frame
  have ub := (a.balance.part hj p (invAt1760 hr) (by decide +kernel) r0.2.1 r0.2.2.1).2
  have mono := Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr
    (show size (misses G (H j) x) ≤ size (H j) from sizeMono (fun _ t => t.1))) p
  unfold singleHi missed
  unfold drift at ub
  grind

theorem Pressure.seatsAfter (a : Pressure G P L W A H r prev i B u v k l F)
    {s : V → Rat} {D : Rat} (hr : 1760 ≤ r)
    (hj : heavyLabels P L j) (hx : H j x) (own : z=missed G (H j) (r:Rat)⁻¹ x)
    (served : Served W s (r:Rat)⁻¹ D) (b : V) (tb : required P L P b) :
    z-D ≤ available G (fun v => v=x) H s (r:Rat)⁻¹ b := by
  have p := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (show 0 < r by omega)))
  have list := served.oneWidth p a.opt.split tb.1 G x
  have charge := served.localLoss p a.opt.split tb.1
  have lo := a.heavyFloor hr hj hx own b tb.1
  grind

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Pressure.singleSeats
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Pressure.singleCeiling
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Pressure.heavyAbove
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Pressure.seatsAfter
