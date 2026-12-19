/- Derived from SeatsClose.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760HeavySeats
import LowTry1760SlotFinishOne
import LowTry1760NearOffers
import LowTry1760NearRange

noncomputable section
open Classical Private617
namespace FixGraph.Front.Extension
open Replacement Inversion
set_option maxHeartbeats 6200000
set_option maxRecDepth 64000

variable {V U : Type} [Space V] [Space U] {G : Graph V} {P L W skip : V → Prop}
variable {A H : V → V → Prop} {v : Row} {l : V → Rat} {F : V → V → Rat}
variable {r i prev : Nat} {B u z w y α : Rat} {k m d : V → Int} {x j : V}
variable {f : V × U → V}
variable (a : Pressure G P L W A H r prev i B u v k l F)
variable (hr : 1760 ≤ r) (frame : Frame G P (r:Int)) (bound : cap G (allV V) (r:Int))
variable (need : Needed G P L (fun t => t=x) P (r:Int))
variable (hj : heavyLabels P L j) (hx : H j x)
variable (own : z=missed G (H j) (r:Rat)⁻¹ x)
variable (c : SinglePlan G P L W skip x H r v B u ((v.n+i:Nat):Int) l m d f α)
variable (rest : rows (resting G L P (fun t => t=x)) (fun b => rows (fun t => t=x) (F b)) ≤ z-w)
variable (light : ∀ b, specials G L P (fun t => t=x) b →
  y ≤ (size (safeList G (fun t => t=x) (sole G P) b):Rat)*(r:Rat)⁻¹)
include a hr frame bound need hj hx own c rest light

theorem Pressure.closeNear
    (limit : collected P F x ≤ z) (sz : v.s ≤ z)
    (zb : z ≤ baseMass v B u ((v.n+i:Nat):Int)/2)
    (geom : let K := ((v.n+i:Nat):Int)
            Near v.s (1/1760) (Replacement.budget v B u K) (margin v B u K)
              (singleCost v B u K) (baseMass v B u K))
    (py : 0 < y)
    (test : let K := ((v.n+i:Nat):Int)
            let D := singleCost v B u K
            let e := (1:Rat)/1760
            let h := max 0 (-widthDelta W r K)
            let E := lowEnd v.s e (Replacement.budget v B u K) h z
            let d := z-D+h
            ∀ s, SevenCaps s (Replacement.budget v B u K) e (margin v B u K) (lastX v B u K)
              K (singleQ v B u K) (singleLand v B u K) v.a (singleC v B u K) (singleW v B u K)
              true → clears s E (1-z-e) (E-z+d) (1-z-e-D) d y (remnant v e 1 v.p1 (z-w))) :
    False := by
  dsimp only at geom
  obtain ⟨hn,hm,hd,ub⟩ := a.singleSeats hr frame
  obtain ⟨_,pd,ez,_,le,lt⟩ := geom.window hn hm sz zb
  have ph : 0 < 1-z-1/1760-singleCost v B u ((v.n+i:Nat):Int) := by grind
  have home : z ≤ missed G (H j) (r:Rat)⁻¹ x := by grind
  have lower := a.seatsAfter hr hj hx own c.run.served
  refine c.settle a hr frame bound need rest pd py ?_ light ?_
  · intro b tb
    have e := lower b ⟨tb,tb.1⟩
    unfold firstDue
    grind

  intro o
  dsimp only [singleReady] at o
  unfold singleTerms
  apply o.nearOffers (present:=true) c.alloc c.one c.count hj c.bill c.lamp (by simp)
    (fun i ti si => (drawnMain i ti si).1) home c.run.served
    geom.start.2.1 ub a.balance.credit (a.heavyAbove hj hx limit sz)
    hn hd pd py ez ph
  rw [c.label]
  exact test

theorem Pressure.closeHigh
    (sz : v.s ≤ z) (py : 0 < y)
    (test : let K := ((v.n+i:Nat):Int)
            let D := singleCost v B u K
            let e := (1:Rat)/1760
            let d := z-D
            ∀ s, SevenCaps s (Replacement.budget v B u K) e (margin v B u K) (lastX v B u K)
              K (singleQ v B u K) (singleLand v B u K) v.a (singleC v B u K) (singleW v B u K)
              true → clears s z z d d d y (remnant v e 1 v.p1 (z-w))) :
    False := by
  obtain ⟨hn,_,hd,_⟩ := a.singleSeats hr frame
  have pd : 0 < z-singleCost v B u ((v.n+i:Nat):Int) := by
    have := (remaining a.stop.checked).2.1
    grind
  have lower := a.seatsAfter hr hj hx own c.run.served
  have home : z ≤ missed G (H j) (r:Rat)⁻¹ x := by grind
  refine c.settle a hr frame bound need rest pd py ?_ light ?_
  · intro b tb
    have e := lower b ⟨tb,tb.1⟩
    grind

  intro o
  dsimp only [singleReady] at o
  unfold singleTerms
  apply o.highWrapper (present:=true) c.alloc c.one c.count hj c.bill c.lamp (by simp)
    (fun i ti si => (drawnMain i ti si).1) home c.run.served
    (fun i ti _ => a.heavyFloor hr hj hx own i ti)
    hn hd pd py
  rw [c.label]
  exact test

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Pressure.closeNear
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Pressure.closeHigh
