/- Derived from Height.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760NearWidth
import LowTry1760UpperRange
import LowTry1760HeavyRead
import LowTry1760SpecialShare
noncomputable section
open Classical Private617
namespace FixGraph.Front.Extension
open Replacement Inversion
set_option maxHeartbeats 4500000
set_option maxRecDepth 64000


structure Height (v : Row) (e η K U x A C W Q B D hi : Rat) : Prop where
  near : Near v.s e U η D B
  light : LightGuard v e
  toll : UpLines (remnant v e 1 v.p1)
  last : HeavyFacts v e η K U x A C W Q B D hi v.s (B-v.s) (v.s-D+η)
  zero : HeavyFacts v e η K U x A C W Q B D hi v.s (B-v.s+η/(2*v.s-e)) (v.s-D)
  middle : HeavyFacts v e η K U x A C W Q B D hi (B/2) (max (B/2) (B-B/2)) (B/2-D)
  cross : let t := min hi (highCorner v e hi)
          HeavyFacts v e η K U x A C W Q B D hi t (max t (B-t)) (t-D)
  upper : HeavyFacts v e η K U x A C W Q B D hi hi (max hi (B-hi)) (hi-D)

variable {v : Row} {e η K U x A C W Q B D hi z E pay h w : Rat}
variable {s : Seven} {present : Bool}
variable (g : Height v e η K U x A C W Q B D hi)
variable (bill : SevenCaps s U e η x K Q (min (v.a*Q) ((load v e 1 v.p1).cap*A)) v.a C W present)
namespace Height

def curve (r : Height v e η K U x A C W Q B D hi) : Curve :=
  ⟨highFloor v,v.w,peakT v e,peakSlope v e hi,remnant v e 1 v.p1,
    r.light.pw,r.zero.floor,r.zero.tau,r.zero.slope,r.toll⟩

theorem widthEq (w : Rat) :
    g.curve.width w=max v.w (1-v.a-v.l-paidPeak v e hi w) := by
  unfold paidPeak
  have a := g.zero.slope
  rw [show max 0 (peakSlope v e hi)=peakSlope v e hi by rw [Rat.max_def]; split <;> grind]
  rfl

theorem fullPos : 0 < g.curve.F := by
  have := g.curve.pl; have := g.curve.fl; grind

include bill

theorem lowEndpoint (lo : 0 ≤ h) (up : h ≤ η) (sz : v.s ≤ z) (zb : z ≤ B/2)
    (raw : HeavyFacts v e η K U x A C W Q B D hi z
      (lowEnd v.s e U h z) (firstDue D z h)) : atLow g.curve s v.s e U D z h := by
  have all : SevenCaps s U e η x K Q (min (v.a*Q) ((load v e 1 v.p1).cap*A)) v.a C W true :=
    ⟨bill.total,bill.light,by simp,bill.tier⟩
  obtain ⟨pz,pd,ze,eh,dl,li⟩ := g.near.window lo up sz zb
  have pe : 0 < lowEnd v.s e U h z := by grind
  exact ⟨all.chosen pd g.fullPos dl pe eh li raw.full.quote,
    all.chosen pd (g.curve.positive z) dl pe eh li raw.endpt.quote⟩

theorem highEndpoint {H EL HD d : Rat} (bz : B/2 ≤ z)
    (raw : HeavyFacts v e η K U x A C W Q B D hi z (max z (B-z)) (z-D))
    (ze : z ≤ E) (zh : z ≤ H) (due : z-D ≤ d) (pl : d ≤ EL) (pt : d ≤ HD) :
    g.curve.ends s z E H EL HD d := by
  have eq : max z (B-z) = z := by rw [Rat.max_def]; split <;> grind
  rw [eq] at raw
  have all : SevenCaps s U e η x K Q (min (v.a*Q) ((load v e 1 v.p1).cap*A)) v.a C W true :=
    ⟨bill.total,bill.light,by simp,bill.tier⟩
  have p := raw.positive
  have pd : 0 < d := by grind
  have pz : 0 < z := by have := g.near.start.1; have := g.near.order; grind
  exact ⟨all.base pd g.fullPos pl pt pz ze zh due (raw.full.direct rfl),
    all.base pd (g.curve.positive z) pl pt pz ze zh due (raw.endpt.direct rfl)⟩
end Height

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Height.lowEndpoint
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Height.highEndpoint
