/- Derived from UpperChord.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760SevenChord

/-! On the upper interval both ordinary widths are z. The factor d cancels
in all the terms involving one of the two remaining ordinary classes. -/
noncomputable section
open Classical Private617
namespace FixGraph.Front.Extension
open Replacement Inversion
set_option maxHeartbeats 4500000
set_option maxRecDepth 64000


def topCost (s : Seven) (z y : Rat) :=
  (s.A+s.B+s.C+s.F)*(1/z) + (s.X+s.Y+s.Z)*(1/y)

variable {s : Seven} {z y d u D k z₀ z₁ y₀ y₁ u₀ u₁ : Rat}

theorem uniformScore (s : Seven) (pz : 0 < z) (py : 0 < y) (pd : 0 < d) :
    s.cost z z d d d y = topCost s z y := by
  have sub (x : Rat) (px : 0 < x) : d/(d*x) = 1/x := by
    have q := Rat.mul_pos pd px
    have a : d/(d*x)*(d*x)=d := Rat.div_mul_cancel (by grind)
    have b : 1/x*x=1 := Rat.div_mul_cancel (by grind)
    have c := congrArg (fun w => d*w) b
    exact Rat.le_antisymm (canR q (by grind)) (canR q (by grind))
  unfold Seven.cost topCost
  rw [sub z pz,sub y py]
  grind

theorem chargeBlend (s : Seven) (lo : 0 ≤ k) (hi : k ≤ 1)
    (z0 : 0 < z₀) (ge : z₀ ≤ z₁) (eq : mix k z₀ z₁=z)
    (ypos : Falling k y y₀ y₁)
    (bill : u ≤ mix k u₀ u₁)
    (l : topCost s z₀ y₀+u₀ < z₀-D)
    (r : topCost s z₁ y₁+u₁ < z₁-D) :
    topCost s z y+u < z-D := by
  have q : Falling (1-k) z z₁ z₀ := ⟨z0,ge,by unfold mix at *; grind⟩
  have p : 0 ≤ s.A+s.B+s.C+s.F := by
    have := s.pa; have := s.pb; have := s.pc; have := s.pf; grind
  have u' : 0 ≤ s.X+s.Y+s.Z := by
    have := s.px; have := s.py; have := s.pz; grind
  have a := scaleAlong p (q.inverse (by grind) (by grind))
  have shift (a b : Rat) : mix (1-k) b a=mix k a b := by unfold mix; grind
  rw [shift] at a
  have step : topCost s z y + u ≤ mix k (topCost s z₀ y₀+u₀) (topCost s z₁ y₁+u₁) :=
    plusChord (plusChord a (scaleAlong u' (ypos.inverse lo hi))) bill
  have g := blendLt lo hi l r
  rw [show mix k (z₀-D) (z₁-D) = z-D by unfold mix at *; grind] at g
  exact (show ∀ a b c : Rat, a ≤ b → b < c → a < c by intros; grind) _ _ _ step g

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.uniformScore
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.chargeBlend
