/- Derived from SlotResolve.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760SlotApply
import LowTry1760SlotPair
import LowTry1760PairShare
import LowTry1760FullBlocks

noncomputable section
open Classical Private617
namespace FixGraph.Front.Extension
open Replacement Inversion
set_option maxHeartbeats 11000000
set_option maxRecDepth 76000
variable {V : Type} [Space V] {G : Graph V}
variable {P Q L W : V → Prop} {A H : V → V → Prop} {F : V → V → Rat}
variable {n i prev : Nat} {B u : Rat} {v : Row} {k : V → Int} {l : V → Rat}
variable {x y j : V}

/-- No deficient pair of nonadjacent points of the same primary part can
carry combined credit below σ. Applies to any required set omitting its label. -/
theorem Pressure.pairImpossible (a : Pressure G P L W A H n prev i B u v k l F)
    (hr : 1760 ≤ n) (nv : num V = (n:Int)*n+1)
    (frame : Frame G P (n:Int)) (tg : Tangents G (n:Int))
    (bound : cap G (allV V) (n:Int))
    (need : Needed G P L (fun t => t=x ∨ t=y) Q (n:Int))
    (pj : P j) (hx : primary G P L A H j x) (hy : primary G P L A H j y)
    (no : ¬G.adj x y) (bad : collected P F x + collected P F y < v.s)
    (omitJ : ∀ t, Q t → t≠j) : False := by
  let X := fun t => t=x ∨ t=y
  let O := resting G L Q X
  let S := specials G L Q X
  have cnt : size X=2 := by
    have ne : y≠x := by rintro rfl; exact no (G.refl _)
    unfold X
    rw [addPoint (fun t => t=x) y ne,show size (fun t => t=x)=1 from sing x]
    omega
  have sn : size S ≤ 2 := by have t : size S ≤ size X := need.special; omega
  have jp : ((2:Rat)=1 ∧ v.p2=v.p1) ∨ ((2:Rat)=2 ∧ v.p2=v.p2) := Or.inr ⟨rfl,rfl⟩
  obtain ⟨skip,block⟩ := a.chooseBlocking hr (O:=O) (fun _ t => t.1) X
  have pay := a.blocks (X:=X) (Q:=Q) hr frame jp (by rw [cnt,Rat.intCast_ofNat]) block
  obtain ⟨N,m,d,f,α,run⟩ := a.assign hr nv frame jp pay

  have served := run.served
  rw [lossCap,if_neg (show (2:Rat)≠1 by decide +kernel)] at served
  obtain ⟨⟨π,mixture⟩,joint⟩ := a.pairBoth hr frame need pj hx hy bad omitJ served
  have dis (t : V) (rt : O t) (st : S t) : False := by
    obtain ⟨_,_,z,h,e⟩ := st
    exact rt.2.2 z h e
  obtain ⟨w,lo,hi,lim,light⟩ := a.pairShare hr pj hx hy no bad (O:=O) (S:=S)
    (fun t rt => a.stop.sub t rt.1) (fun _ st => st.1) (fun t st => omitJ t st.2.1) dis
  obtain ⟨pf,ord,_,_⟩ := pairAcceptance a.stop.checked
  have g : LightGuard v (1/1760) := lightGuard a.stop.row
  have pos := pairPositive g (by decide +kernel) lo hi pf (by grind)
  have upper := (a.allocate hr frame tg jp sn).1.fee
  apply a.settle hr frame bound need jp block run (a.serviceCap hr frame jp)
    upper lim mixture.positive pos (fun _ j => mixture.minimum j) light
  intro z
  exact a.pairApply hr frame tg sn lo hi mixture joint z

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Pressure.pairImpossible
