/- Derived from HeavySingleton.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760SeatsClose
import LowTry1760LowTests

/-! Pay the ordinary rows and the single special light label, if present,
using the same split of the prescribed vertex's credit.  The test at
present=true is valid even when the set of special labels is empty. -/
noncomputable section
open Classical Private617
namespace FixGraph.Front.Extension
open Replacement Inversion
set_option maxHeartbeats 6800000
set_option maxRecDepth 64000

variable {V : Type} [Space V] {G : Graph V} {P L W : V → Prop}
variable {A H : V → V → Prop} {v : Row} {l : V → Rat} {F : V → V → Rat}
variable {r i prev : Nat} {B u : Rat} {k : V → Int} {x j : V}

theorem Pressure.heavySingleton (a : Pressure G P L W A H r prev i B u v k l F)
    (hr : 1760 ≤ r) (nv : num V = (r:Int)*r+1)
    (frame : Frame G P (r:Int)) (bound : cap G (allV V) (r:Int))
    (tg : Tangents G (r:Int)) (need : Needed G P L (fun t => t=x) P (r:Int))
    (hj : heavyLabels P L j) (bad : deficient G (H j) (r:Rat)⁻¹ (collected P F) x)
    (far : v.s ≤ missed G (H j) (r:Rat)⁻¹ x) : False := by
  let X := fun t => t=x
  let O := resting G L P X
  let S := specials G L P X
  let K := ((v.n+i:Nat):Int)
  let z := missed G (H j) (r:Rat)⁻¹ x
  have wx := a.opt.split.inside hj bad.1
  have hi := a.singleCeiling hr frame hj x
  have limit : collected P F x ≤ z := Rat.le_of_lt bad.2
  have hits (b : V) (sb : S b) : G.adj x b := by
    obtain ⟨_,_,t,xt,edge⟩ := sb
    change t=x at xt
    rw [xt] at edge
    exact edge
  have dis (b : V) (ob : O b) (sb : S b) : False :=
    ob.2.2 x rfl (hits b sb)
  obtain ⟨w,nw,wz,rest,light⟩ := a.heavyShare (S:=S) (O:=O) hr wx
    (fun _ ob => ob.2.1) (fun _ sb => sb.1) hits dis limit hi
  obtain ⟨skip,N,m,d,f,α,c⟩ := a.planSingle hr nv frame tg need
  by_cases low : z ≤ baseMass v B u K/2
  · obtain ⟨hn,hm,_,_⟩ := a.singleSeats hr frame
    obtain ⟨geom,py,test⟩ := a.lowTests hr frame far low hn hm nw wz true
    exact a.closeNear hr frame bound need hj bad.1 rfl c rest light limit far low geom py test
  have high : baseMass v B u K/2 ≤ z := by grind
  obtain ⟨_,py,test⟩ := a.highTests hr frame high hi nw wz true
  exact a.closeHigh hr frame bound need hj bad.1 rfl c rest light far py test

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Pressure.heavySingleton
