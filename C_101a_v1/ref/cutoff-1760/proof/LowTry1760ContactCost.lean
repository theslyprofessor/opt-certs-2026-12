/- Derived from ContactCost.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760WindowCurve

/-! A contact budget w both shortens the special list and reduces
the sum of credits left for ordinary contacts. Use both effects. -/
noncomputable section
open Classical Private617
namespace FixGraph.Front.Extension
open Replacement Inversion
set_option maxHeartbeats 4500000
set_option maxRecDepth 64000


namespace Curve
variable {s : Seven} {E H EL HD d z w x y k : Rat} (c : Curve)

def ends (s : Seven) (z E H EL HD d : Rat) : Prop :=
  clears s E H EL HD d c.F (c.toll z) ∧
  clears s E H EL HD d (c.width z) (c.toll (max 0 (z-c.corner)))

theorem interior (p : 0 < E) (q : 0 < H) (r : 0 < EL) (t : 0 < HD)
    (nd : 0 ≤ d) (nw : 0 ≤ w) (wz : w ≤ z) (u : c.ends s z E H EL HD d) :
    clears s E H EL HD d (c.width w) (c.toll (z-w)) := by
  obtain ⟨a,b,g,f,h⟩ := c.onto (show 0 ≤ z by grind)
  have right := u.2
  rw [←f,←h] at right
  by_cases le : c.endW z ≤ w
  · have same : c.width (c.endW z) ≤ c.width w := by rw [f]; exact c.down wz
    exact weakenPrice p q r t (c.positive _) nd same
      (c.over.mono (by grind) (by grind)) right
  have left := u.1
  obtain ⟨k,lo,hi,j⟩ := qInterp (show 0 < c.endW z by grind) nw (show w ≤ c.endW z by grind)
  have y := c.drop lo hi a g
  rw [j,c.origin] at y
  have ex := c.over.convex (show 0 ≤ z by grind) (show 0 ≤ z-c.endW z by grind) lo hi
  rw [show mix k z (z-c.endW z)=z-w by unfold mix at *; grind] at ex
  exact sevenChord lo hi (fallStay _ p) (fallStay _ q) (fallStay _ r) (fallStay _ t)
    (keepAlong _ nd) (flatLe _ _) y ex left right

variable {e₀ e₁ h₀ h₁ a₀ a₁ b₀ b₁ d₀ d₁ : Rat}

theorem between (lo : 0 ≤ k) (hi : k ≤ 1)
    (a : Falling k E e₀ e₁) (b : Falling k H h₀ h₁)
    (f : Falling k EL a₀ a₁) (g : Falling k HD b₀ b₁)
    (p : Along k d d₀ d₁) (q : mix k d₀ d₁ = d)
    (nn : 0 ≤ x) (up : x ≤ y) (pre : y ≤ c.corner)
    (eq : mix k x y = z)
    (l : c.ends s x e₀ h₀ a₀ b₀ d₀) (r : c.ends s y e₁ h₁ a₁ b₁ d₁) :
    c.ends s z E H EL HD d := by
  have m : mix k d₀ d₁ ≤ d := by rw [q]; exact Rat.le_refl
  constructor
  · have pp : 0 < c.F := by have := c.fl; have := c.pl; grind
    rw [←eq]
    exact sevenChord lo hi a b f g p m (fallStay _ pp) (c.over.convex nn (by grind) lo hi) l.1 r.1
  · have dy := c.drop lo hi up pre
    rw [eq] at dy
    have m1 := mixBound lo hi (show -y ≤ -x by grind)
    have zy : z ≤ y := by unfold mix at *; grind
    have zero (w : Rat) (h : w ≤ c.corner) : max 0 (w-c.corner) = 0 := by
      rw [Rat.max_def]; split <;> grind
    have toll : c.toll (max 0 (z-c.corner)) ≤
        mix k (c.toll (max 0 (x-c.corner))) (c.toll (max 0 (y-c.corner))) := by
      rw [zero x (by grind),zero y pre,zero z (by grind)]
      exact leFlat _ _
    exact sevenChord lo hi a b f g p m dy toll l.2 r.2

end Curve
end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Curve.interior
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Curve.between
