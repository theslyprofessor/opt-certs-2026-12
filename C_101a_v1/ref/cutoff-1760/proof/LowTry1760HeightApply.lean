/- Derived from HeightApply.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760Height
noncomputable section
open Classical Private617
namespace FixGraph.Front.Extension
open Replacement Inversion
set_option maxHeartbeats 4500000
set_option maxRecDepth 64000

variable {v : Row} {e η K U x A C W Q B D hi z E pay h w : Rat}
variable {s : Seven} {present : Bool}
variable (g : Height v e η K U x A C W Q B D hi)
variable (bill : SevenCaps s U e η x K Q (min (v.a*Q) ((load v e 1 v.p1).cap*A)) v.a C W present)
namespace Height
include bill

theorem lowPass (lo : 0 ≤ h) (up : h ≤ η) (sz : v.s ≤ z) (zb : z ≤ B/2)
    (nw : 0 ≤ w) (wz : w ≤ z) :
    let E := lowEnd v.s e U h z
    let H := 1-z-e
    let d := firstDue D z h
    clears s E H (E-z+d) (H-D) d (g.curve.width w) (remnant v e 1 v.p1 (z-w)) := by
  have mid := g.near.order
  have co : B/2 ≤ g.curve.corner := g.zero.corner
  have eq := g.near.base
  have left : atLow g.curve s v.s e U D v.s 0 := by
    apply g.lowEndpoint bill Rat.le_refl g.near.nn Rat.le_refl mid
    have e0 : lowEnd v.s e U 0 v.s=B-v.s+η/(2*v.s-e) := by
      rw [eq]; unfold lowEnd; simp only [Rat.div_def]; grind
    rw [e0,firstDue,Rat.add_zero]
    exact g.zero
  have right : atLow g.curve s v.s e U D v.s η := by
    apply g.lowEndpoint bill g.near.nn Rat.le_refl Rat.le_refl mid
    rw [show lowEnd v.s e U η v.s=B-v.s by rw [eq]; rfl]
    exact g.last
  have base : atLow g.curve s v.s e U D (B/2) h := by
    obtain ⟨_,_,ze,eh,dl,li⟩ := g.near.window lo up mid Rat.le_refl
    exact g.highEndpoint bill Rat.le_refl g.middle ze (Rat.le_trans ze eh)
      (show B/2-D ≤ firstDue D (B/2) h by unfold firstDue; grind) dl (Rat.le_trans dl li)
  have beginAt := g.near.byLoss lo up co left right
  have u := g.near.byWidth lo up co sz zb beginAt base
  obtain ⟨pz,pd,ze,eh,dl,li⟩ := g.near.window lo up sz zb
  exact g.curve.interior (by grind) (by grind) (by grind) (by grind)
    (Rat.le_of_lt pd) nw wz u

theorem highPass (bz : B/2 ≤ z) (zh : z ≤ hi) (nw : 0 ≤ w) (wz : w ≤ z) :
    clears s z z (z-D) (z-D) (z-D) (g.curve.width w) (remnant v e 1 v.p1 (z-w)) := by
  have p := g.near.start.1
  have o := g.near.order
  have q := g.near.pay
  have co : B/2 ≤ g.curve.corner := g.zero.corner
  have test : ∀ t, B/2 ≤ t →
      HeavyFacts v e η K U x A C W Q B D hi t (max t (B-t)) (t-D) →
      g.curve.summit s D t := by
    intro t bt raw
    apply (g.curve.summitEq (by grind : 0 < t) raw.positive).mpr
    exact g.highEndpoint bill bt raw Rat.le_refl Rat.le_refl Rat.le_refl Rat.le_refl Rat.le_refl
  have l := test _ Rat.le_refl g.middle
  have m := test (min hi g.curve.corner) (by rw [Rat.min_def]; split <;> grind) g.cross
  have r := test _ (Rat.le_trans bz zh) g.upper
  have u := g.curve.summitAll (by grind) bz zh co l m r
  have a : 0 < z := by grind
  have b : 0 < z-D := by grind
  exact g.curve.interior a a b b (Rat.le_of_lt b) nw wz ((g.curve.summitEq a b).mp u)
end Height

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Height.lowPass
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Height.highPass
