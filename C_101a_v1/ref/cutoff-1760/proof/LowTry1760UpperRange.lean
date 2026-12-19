/- Derived from UpperRange.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760UpperChord
import LowTry1760ContactCost
noncomputable section
open Classical Private617
namespace FixGraph.Front.Extension
open Replacement Inversion
set_option maxHeartbeats 4500000
set_option maxRecDepth 64000


namespace Curve
variable (c : Curve) {s : Seven} {z d D z₀ z₁ k : Rat}

def summit (s : Seven) (D z : Rat) :=
  topCost s z c.F + c.toll z < z-D ∧
  topCost s z (c.width z) + c.toll (max 0 (z-c.corner)) < z-D

theorem summitEq (p : 0 < z) (q : 0 < z-D) :
    c.summit s D z ↔ c.ends s z z z (z-D) (z-D) (z-D) := by
  have pp : 0 < c.F := by have := c.pl; have := c.fl; grind
  unfold summit ends clears
  rw [uniformScore s p pp q,uniformScore s p (c.positive _) q]

theorem summitStep (p : 0 < z₀) (up : z₀ ≤ z) (down : z ≤ z₁)
    (line : z₁ ≤ c.corner ∨ c.corner ≤ z₀)
    (l : c.summit s D z₀) (r : c.summit s D z₁) : c.summit s D z := by
  by_cases eq : z₀=z₁
  · rw [show z=z₀ by grind]; exact l
  obtain ⟨j,lo,hi,atZ⟩ := qInterp (show z₀ < z₁ by grind) up down
  constructor
  · have pp : 0 < c.F := by have := c.pl; have := c.fl; grind
    have toll := c.over.convex (Rat.le_of_lt p) (show 0 ≤ z₁ by grind) lo hi
    rw [atZ] at toll
    exact chargeBlend s lo hi p (by grind) atZ (fallStay j pp) toll l.1 r.1
  · have yz : Falling j (c.width z) (c.width z₀) (c.width z₁) := by
      rcases line with pre|post
      · rw [←atZ]; exact c.drop lo hi (by grind) pre
      · rw [c.after post,c.after (x:=z) (by grind),c.after (x:=z₁) (by grind)]
        exact fallStay j c.pl
    have ex := c.over.convex (maxBoth 0 (z₀-c.corner)).1 (maxBoth 0 (z₁-c.corner)).1 lo hi
    have v := blendLe lo hi (maxBoth 0 (z₀-c.corner)).1 (maxBoth 0 (z₁-c.corner)).1
    have t := blendLe lo hi (maxBoth 0 (z₀-c.corner)).2 (maxBoth 0 (z₁-c.corner)).2
    have u : max 0 (z-c.corner) ≤ mix j (max 0 (z₀-c.corner)) (max 0 (z₁-c.corner)) := by
      rw [Rat.max_def]; unfold mix at *; split <;> grind
    have toll := Rat.le_trans (c.over.mono (maxBoth _ _).1 u) ex
    exact chargeBlend s lo hi p (by grind) atZ yz toll l.2 r.2

theorem summitAll (p : 0 < z₀) (up : z₀ ≤ z) (down : z ≤ z₁)
    (line : z₀ ≤ c.corner)
    (l : c.summit s D z₀) (m : c.summit s D (min z₁ c.corner))
    (r : c.summit s D z₁) : c.summit s D z := by
  have h := minCaps z₁ c.corner
  by_cases w : z ≤ min z₁ c.corner
  · exact c.summitStep p up w (Or.inl h.2) l m
  · have q : min z₁ c.corner = c.corner := by rw [Rat.min_def] at *; split <;> grind
    rw [q] at m w
    exact c.summitStep (by grind) (by grind) down (Or.inr Rat.le_refl) m r

end Curve
end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Curve.summitAll
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Curve.summitEq
