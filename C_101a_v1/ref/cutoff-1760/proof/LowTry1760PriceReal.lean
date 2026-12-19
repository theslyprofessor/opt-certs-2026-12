/- Derived from PriceReal.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760PairMass
import LowTry1760Remaining

/-! Charge a prescribed pair using only facts forced by the selected row. -/
noncomputable section
open Classical Private617
namespace FixGraph.Front.Extension
open Replacement Inversion
set_option maxHeartbeats 8200000
set_option maxRecDepth 65000
variable {V : Type} [Space V] {G : Graph V} {P L W Q : V → Prop} {r prev i : Nat}
variable {u B : Rat} {v : Row} {k : V → Int} {l s : V → Rat} {A H F0 : V → V → Prop}
variable {F : V → V → Rat}

def widthDelta (W : V → Prop) (r : Nat) (K : Int) :=
  ((size W-K*(r:Int):Int):Rat)*(r:Rat)⁻¹

theorem Pressure.roomPos (a : Pressure G P L W A H r prev i B u v k l F)
    (hr : 1760 ≤ r) (frame : Frame G P (r:Int)) :
    let K := ((v.n+i:Nat):Int)
    0 ≤ room v B u K ∧ 0 ≤ margin v B u K ∧
    -margin v B u K ≤ widthDelta W r K ∧ widthDelta W r K ≤ lastX v B u K := by
  intro K
  obtain ⟨_,up,_,lo,fee⟩ := a.prices
  have rp : 0 < (r:Rat) := Rat.natCast_pos.mpr (by omega)
  have p := Rat.le_of_lt (Rat.inv_pos.mpr rp)
  have nn (j : V) (lj : L j) : 0 ≤ ((r:Int)-size (sole G P j):Int) :=
    Int.sub_nonneg.mpr (frame.limit j (a.stop.sub j lj))
  have pa : 0 ≤ room v B u K := by
    apply Rat.le_trans _ fee
    rw [Rat.div_def,←qCast]
    exact Rat.mul_nonneg (qNonneg fun j lj => Rat.intCast_nonneg.mpr (nn j lj)) p
  obtain ⟨_,_,sp,su,_⟩ := rowGuards v a.stop.row
  have plus : 0 ≤ margin v B u K := etaNN pa a.stop.reserve.2 sp su
  have low : 1/(r:Rat)-margin v B u K ≤ widthDelta W r K := lo
  rw [Rat.div_def,Rat.one_mul] at low
  exact ⟨pa,plus,by grind,up⟩

theorem Pressure.pairEstimate (a : Pressure G P L W A H r prev i B u v k l F)
    (hr : 1760 ≤ r) (frame : Frame G P (r:Int))
    {x y j b : V} (pj : P j)
    (hx : primary G P L A H j x) (hy : primary G P L A H j y)
    (bad : collected P F x + collected P F y < v.s)
    (o : ∀ i, Q i → i≠j) (ri : required P L Q b) :
    let K := ((v.n+i:Nat):Int)
    let ρ := (r:Rat)⁻¹
    Served W s ρ (doubleCost v B u K + widthDelta W r K) →
    ∃ π, LossMixture (required P L Q) (doubleMinimum v B u K) (1-2*v.s-1/1760)
      (available G (fun w => w=x ∨ w=y) H s ρ) π := by
  intro K ρ served
  have rp : 0 < (r:Rat) := Rat.natCast_pos.mpr (by omega)
  have p := Rat.le_of_lt (Rat.inv_pos.mpr rp)
  have cut := invAt1760 hr
  have g : LightGuard v (1/1760) := by
    simpa only [Rat.natCast_ofNat] using lightGuard a.stop.row
  have u1 := g.sigma
  have u2 := g.top
  have q := a.roomPos hr frame
  have guard := remaining a.stop.checked
  exact a.ledger.pairMass a.parts pj hx hy bad p o ri a.opt.split a.balance served
      (by grind) (by grind) (by decide +kernel) q.2.1 q.2.2.1 guard.2.2.2.2.1

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Pressure.pairEstimate
