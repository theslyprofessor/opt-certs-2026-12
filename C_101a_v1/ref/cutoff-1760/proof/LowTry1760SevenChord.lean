/- Derived from SevenChord.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760ChordRate

noncomputable section
open Classical Private617
namespace FixGraph.Front.Extension
open Replacement Inversion
set_option maxHeartbeats 4500000
set_option maxRecDepth 64000


def clears (s : Seven) (E H EL HD d y extra : Rat) :=
  s.cost E H EL HD d y + extra < d

variable {s : Seven}
variable {k e e₀ e₁ h h₀ h₁ a a₀ a₁ b b₀ b₁ d d₀ d₁ y y₀ y₁ u u₀ u₁ : Rat}

/-- Interpolate an upper bound on the same score at both endpoints. -/
theorem sevenChord (lo : 0 ≤ k) (hi : k ≤ 1)
    (E : Falling k e e₀ e₁) (H : Falling k h h₀ h₁)
    (A : Falling k a a₀ a₁) (B : Falling k b b₀ b₁)
    (D : Along k d d₀ d₁) (eq : mix k d₀ d₁ ≤ d)
    (Y : Falling k y y₀ y₁) (U : u ≤ mix k u₀ u₁)
    (left : clears s e₀ h₀ a₀ b₀ d₀ y₀ u₀)
    (right : clears s e₁ h₁ a₁ b₁ d₁ y₁ u₁) :
    clears s e h a b d y u := by
  have t := plusChord (scaleAlong s.pa (E.inverse lo hi)) (scaleAlong s.pb (H.inverse lo hi))
  have t1 := plusChord t (scaleAlong s.pc (alongDiv lo hi D A H))
  have t2 := plusChord t1 (scaleAlong s.pf (alongDiv lo hi D B H))
  have t3 := plusChord t2 (scaleAlong s.px (Y.inverse lo hi))
  have t4 := plusChord t3 (scaleAlong s.py (alongDiv lo hi D A Y))
  have t5 := plusChord t4 (scaleAlong s.pz (alongDiv lo hi D B Y))
  have middle : s.cost e h a b d y + u ≤
      mix k (s.cost e₀ h₀ a₀ b₀ d₀ y₀ + u₀) (s.cost e₁ h₁ a₁ b₁ d₁ y₁ + u₁) :=
    plusChord t5 U
  have last := blendLt lo hi left right
  unfold clears
  exact (show ∀ p q r z : Rat, p ≤ q → q < r → r ≤ z → p < z by intros; grind)
    _ _ _ _ middle last eq

theorem flatBlend (k c : Rat) : mix k c c=c := by unfold mix; grind

theorem fallStay (k : Rat) (x : 0 < e) : Falling k e e e :=
  ⟨x,Rat.le_refl,by rw [flatBlend]; exact Rat.le_refl⟩

theorem keepAlong (k : Rat) (nn : 0 ≤ d) : Along k d d d :=
  ⟨nn,nn,Rat.le_refl,by rw [flatBlend]; exact Rat.le_refl⟩

theorem leFlat (k a : Rat) : a ≤ mix k a a := by rw [flatBlend]; exact Rat.le_refl
theorem flatLe (k a : Rat) : mix k a a ≤ a := by rw [flatBlend]; exact Rat.le_refl

theorem weakenPrice (p : 0 < e) (q : 0 < h) (x : 0 < a) (r : 0 < b) (w : 0 < y)
    (nd : 0 ≤ d) (j : y ≤ y₀) (f : u₀ ≤ u)
    (l : clears s e h a b d y u) : clears s e h a b d y₀ u₀ := by
  exact sevenChord Rat.le_refl (show (0:Rat) ≤ 1 by decide +kernel)
    (fallStay _ p) (fallStay _ q) (fallStay _ x) (fallStay _ r)
    (keepAlong _ nd) (flatLe _ _) ⟨w,Rat.le_refl,Rat.le_trans (flatLe _ _) j⟩
    (Rat.le_trans f (leFlat _ _)) l l

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.sevenChord
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.weakenPrice
