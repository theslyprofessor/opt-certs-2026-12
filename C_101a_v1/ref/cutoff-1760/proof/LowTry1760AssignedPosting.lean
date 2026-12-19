/- Derived from AssignedPosting.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760AssignedCurve
import LowTry1760AssignedMinimum
import LowTry1760SlotSingle
import LowTry1760RemnantOrigin

/-! The same seven coefficients are used for the two checks, the
    interpolation in z, and the interpolation in the heavy credit w. -/
noncomputable section
open Classical Private617 FixGraph.Front.Inversion FixGraph.Front.Replacement
namespace FixGraph.Front.Extension
set_option maxHeartbeats 6600000
set_option maxRecDepth 66000

def assignedCaps (s : Seven) (v : Row) (B u K : Rat) :=
  SevenCaps s (Replacement.budget v B u K) (1/1760) (margin v B u K)
    (lastX v B u K) K (singleQ v B u K) (singleLand v B u K) v.a
    (singleC v B u K) (singleW v B u K) true

def assignedSize (v : Row) (B u K w : Rat) :=
  lowPrice v.s (1/1760) (margin v B u K) (Replacement.budget v B u K)
    (singleCost v B u K) (max v.s w)

def assignedWidth (v : Row) (z : Rat) := z-v.a*factorL v
def assignedExtra (v : Row) (z w : Rat) := remnant v (1/1760) 1 v.p1 (z-w)

variable {s : Seven} {v : Row} {B u K z w : Rat}

theorem assignedEndpoint (sc : assignedCaps s v B u K)
    (test : assignedTests v B u K z)
    (le : margin v B u K ≤ singleCost v B u K)
    (nn : 0 ≤ remnant v (1/1760) 1 v.p1 z) :
    AssignedBoth s v.s (1/1760) (Replacement.budget v B u K)
      (margin v B u K) (singleCost v B u K) (v.a*factorL v)
      (remnant v (1/1760) 1 v.p1) z := by
  let E := baseMass v B u K-v.s
  let d := lowPrice v.s (1/1760) (margin v B u K) (Replacement.budget v B u K)
    (singleCost v B u K) z
  let d₀ := E+margin v B u K-singleCost v B u K
  unfold assignedCaps at sc
  obtain ⟨py,pd,de,first,second⟩ := test
  have hd : d ≤ d₀ := lowTop _ _ _ _ _ _
  have pd₀ : 0 < d₀ := by have h : 0 < d := pd; grind
  have d₀e : d₀ ≤ E := by unfold d₀; grind
  obtain ⟨a,b⟩ := sc.assigned pd de py Rat.le_refl first
  obtain ⟨c,f⟩ := sc.assigned pd₀ d₀e py nn second
  exact ⟨⟨pd₀,d₀e,py,nn,c,f⟩,⟨pd,de,py,Rat.le_refl,a,b⟩⟩

theorem assignedPosting (sc : assignedCaps s v B u K)
    (left : assignedTests v B u K v.s)
    (right : assignedTests v B u K (v.V+v.a*factorL v))
    (g : LightGuard v (1/1760)) (top : 2*v.l < v.V)
    (checked : capOk v (1/1760) 1 v.p1 = true)
    (pu : 0 ≤ Replacement.budget v B u K) (pn : 0 ≤ margin v B u K)
    (le : margin v B u K ≤ singleCost v B u K)
    (low : v.s ≤ z) (high : z ≤ v.V+v.a*factorL v)
    (nw : 0 ≤ w) (wz : w ≤ z) :
    AssignedPass s (baseMass v B u K-v.s) (assignedSize v B u K w)
      (assignedWidth v z) (assignedExtra v z w) := by
  have ep : (0:Rat) ≤ 1/1760 := by decide +kernel
  have p := g.sigma
  have b := g.top
  have bound : 2*v.s-1/1760 ≤ 1 := by grind
  have over := remnantLines g ep checked top
  have zero : remnant v (1/1760) 1 v.p1 0=0 := remnantZero g ep top
  have nn (t : Rat) (pt : 0 ≤ t) : 0 ≤ remnant v (1/1760) 1 v.p1 t :=
    by have h := over.mono Rat.le_refl pt; rw [zero] at h; exact h
  have a := assignedEndpoint sc left le (nn _ (by grind))
  have h := assignedEndpoint sc right le (nn _ (by grind))
  have middle := h.across a ep p bound pu pn over zero low high
  exact middle.credits ep p bound pu pn over zero low nw wz

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.assignedPosting
