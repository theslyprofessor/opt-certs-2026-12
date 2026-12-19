/- Derived from LowTests.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760HeightApply
import LowTry1760SlotAssigned
import LowTry1760ResidualGuards
import LowTry1760PressureSkip
import LowTry1760PriceReal
import LowTry1760RemnantConvex

/-! Use only the five evaluations in the realised row. -/
noncomputable section
open Classical Private617
namespace FixGraph.Front.Extension
open Replacement Inversion
set_option maxHeartbeats 11000000
set_option maxRecDepth 64000

variable {V : Type} [Space V] {G : Graph V} {P L W Q X skip : V → Prop}
variable {n prev i : Nat} {u B j p : Rat} {k : V → Int}
variable {l : V → Rat} {A H : V → V → Prop} {v : Row}
variable {F : V → V → Rat}
variable {z h w : Rat}
variable (a : Pressure G P L W A H n prev i B u v k l F)
variable (hr : 1760 ≤ n) (frame : Frame G P (n:Int))
include a hr frame

theorem Pressure.tall :
    let K := ((v.n+i:Nat):Int)
    Height v (1/1760) (margin v B u K) K (Replacement.budget v B u K)
      (lastX v B u K) (room v B u K) (singleC v B u K) (singleW v B u K)
      (singleQ v B u K) (baseMass v B u K) (singleCost v B u K) (singleHi v B u K) := by
  intro K
  have g : LightGuard v (1/1760) := lightGuard a.stop.row
  have top : 2*v.l < v.V :=
    (regularOfRow (j:=1) (p:=v.p1) a.stop.row (Or.inl ⟨rfl,rfl⟩)).1
  have pu : 0 ≤ Replacement.budget v B u K := Rat.le_trans (qNonneg a.balance.debit) a.balance.cap
  have pe : 0 ≤ (1:Rat)/1760 := by decide +kernel
  have fee := remnantLines g pe (bothCaps a.stop.checked).1 top
  have r := remaining a.stop.checked
  obtain ⟨l,t,m,c,d⟩ := heavyChecked a.stop.checked
  exact ⟨⟨pe,g.sigma,by have := g.top; grind,(a.roomPos hr frame).2.1,r.2.1,pu,rfl,r.1⟩,
    g,fee,l,t,m,c,d⟩

theorem Pressure.lowTests
    (sz : v.s ≤ z) (zb : z ≤ baseMass v B u ((v.n+i:Nat):Int)/2)
    (hn : 0 ≤ h) (hm : h ≤ margin v B u ((v.n+i:Nat):Int))
    (nw : 0 ≤ w) (wz : w ≤ z) (present : Bool) :
    let K := ((v.n+i:Nat):Int)
    let e := (1:Rat)/1760
    let D := singleCost v B u K
    let y := max v.w (1-v.a-v.l-paidPeak v e (singleHi v B u K) w)
    Near v.s e (Replacement.budget v B u K) (margin v B u K) D (baseMass v B u K) ∧
    0 < y ∧ ∀ s, SevenCaps s (Replacement.budget v B u K) e (margin v B u K)
      (lastX v B u K) K (singleQ v B u K) (singleLand v B u K) v.a (singleC v B u K)
      (singleW v B u K) present →
      let E := lowEnd v.s e (Replacement.budget v B u K) h z
      let d := z-D+h
      clears s E (1-z-e) (E-z+d) (1-z-e-D) d y (remnant v e 1 v.p1 (z-w)) := by
  intro K e D y
  have g := a.tall hr frame
  have eq : g.curve.width w=y := g.widthEq w
  rw [←eq]
  exact ⟨g.near,g.curve.positive w,fun _ h' => g.lowPass h' hn hm sz zb nw wz⟩

theorem Pressure.highTests
    (bz : baseMass v B u ((v.n+i:Nat):Int)/2 ≤ z)
    (zh : z ≤ singleHi v B u ((v.n+i:Nat):Int))
    (nw : 0 ≤ w) (wz : w ≤ z) (present : Bool) :
    let K := ((v.n+i:Nat):Int)
    let e := (1:Rat)/1760
    let D := singleCost v B u K
    let y := max v.w (1-v.a-v.l-paidPeak v e (singleHi v B u K) w)
    Near v.s e (Replacement.budget v B u K) (margin v B u K) D (baseMass v B u K) ∧
    0 < y ∧ ∀ s, SevenCaps s (Replacement.budget v B u K) e (margin v B u K)
      (lastX v B u K) K (singleQ v B u K) (singleLand v B u K) v.a (singleC v B u K)
      (singleW v B u K) present →
      clears s z z (z-D) (z-D) (z-D) y (remnant v e 1 v.p1 (z-w)) := by
  intro K e D y
  have g := a.tall hr frame
  have eq : g.curve.width w=y := g.widthEq w
  rw [←eq]
  exact ⟨g.near,g.curve.positive w,fun _ h' => g.highPass h' bz zh nw wz⟩

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Pressure.tall
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Pressure.lowTests
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Pressure.highTests
