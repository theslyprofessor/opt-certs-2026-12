/- Derived from AssignedInterpolation.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760SevenChord
import LowTry1760AssignPoint

/-! Two simultaneous checks at the same credit. The first check
    uses the lower endpoint for the smallest list and E for all
    others. In the second check all masses equal the midpoint. -/
noncomputable section
open Classical Private617 FixGraph.Front.Inversion FixGraph.Front.Replacement
namespace FixGraph.Front.Extension
set_option maxHeartbeats 5300000
set_option maxRecDepth 64000

structure AssignedPass (s : Seven) (E d y u : Rat) : Prop where
  pos : 0 < d
  high : d ≤ E
  spec : 0 < y
  nn : 0 ≤ u
  first : clears s E E E E d y u
  mid : let m := (d+E)/2
        clears s m m m m m y u

variable {s : Seven} {E d y u D a b k x h t c f : Rat}
variable {d₀ d₁ y₀ y₁ u₀ u₁ h₀ h₁ : Rat}

theorem incrPrice (pe : 0 < E) (py : 0 < y) (pd : 0 < d) (le : d ≤ D)
    (pn : 0 ≤ u) (ok : clears s E E E E d y u) : clears s E E E E D y u := by
  let c := (s.A+s.B)*(1/E)+s.X*(1/y)+u
  let q := (s.C+s.F)/(E*E)+(s.Y+s.Z)/(E*y)
  have eq (z : Rat) : s.cost E E E E z y+u=c+q*z := by
    unfold Seven.cost c q
    simp only [Rat.div_def]
    grind
  have a : 0 ≤ (s.A+s.B)*(1/E) := by
    have g := s.pa
    have h := s.pb
    rw [Rat.div_def,Rat.one_mul]
    exact Rat.mul_nonneg (by grind) (Rat.le_of_lt (Rat.inv_pos.mpr pe))
  have t : 0 ≤ s.X*(1/y) := by
    rw [Rat.div_def,Rat.one_mul]
    exact Rat.mul_nonneg s.px (Rat.le_of_lt (Rat.inv_pos.mpr py))
  have n : 0 ≤ c := by unfold c; grind
  unfold clears at ok ⊢
  rw [eq] at ok ⊢
  have slope : q < 1 := (Rat.mul_lt_mul_right pd).mp (by grind)
  have b := Rat.mul_nonneg (show 0 ≤ 1-q by grind) (show 0 ≤ D-d by grind)
  grind

theorem midChord (lo : 0 ≤ k) (hi : k ≤ 1) (ph : 0 < h₀) (inc : h₀ ≤ h₁)
    (pay : mix k h₀ h₁ ≤ h) (Y : Falling k y y₀ y₁)
    (U : u ≤ mix k u₀ u₁)
    (left : clears s h₀ h₀ h₀ h₀ h₀ y₀ u₀)
    (right : clears s h₁ h₁ h₁ h₁ h₁ y₁ u₁) :
    clears s h h h h h y u := by
  have ya := Y.pos
  have yb := Y.dec
  have yc := Y.lower
  have py : 0 < y := by have := (mixBound lo hi yb).1; grind
  have rev : mix (1-k) h₁ h₀ = mix k h₀ h₁ := by unfold mix; grind
  have a : Falling (1-k) h h₁ h₀ := ⟨ph,inc,by rw [rev]; exact pay⟩
  have lr : 0 ≤ 1-k := by grind
  have hr : 1-k ≤ 1 := by grind
  have hp : 0 < h := by have := (mixBound lr hr inc).1; grind
  have nd : 0 ≤ s.dark := by
    have := s.pa; have := s.pb; have := s.pc; have := s.pf
    unfold Seven.dark
    grind
  have nl : 0 ≤ s.light := by
    have := s.px; have := s.py; have := s.pz
    unfold Seven.light
    grind
  have fee : s.dark/h ≤ mix k (s.dark/h₀) (s.dark/h₁) := by
    have z := scaleAlong nd (a.inverse lr hr)
    simp only [Rat.div_def,mix] at z ⊢
    grind
  have paid : (1/y)*s.light ≤ mix k ((1/y₀)*s.light) ((1/y₁)*s.light) := by
    have z := scaleAlong nl (Y.inverse lo hi)
    unfold mix at z ⊢
    grind
  have z := plusChord (plusChord fee paid) U
  unfold clears at left right ⊢
  rw [s.balanced ph (by grind)] at left
  rw [s.balanced (by grind) ya] at right
  rw [s.balanced hp py]
  have last := blendLt lo hi left right
  grind

theorem AssignedPass.chord (l : AssignedPass s E d₀ y₀ u₀) (r : AssignedPass s E d₁ y₁ u₁)
    (lo : 0 ≤ k) (hi : k ≤ 1) (inc : d₀ ≤ d₁) (pay : mix k d₀ d₁ ≤ d)
    (ed : d ≤ E) (dec : y₁ ≤ y₀) (width : mix k y₀ y₁ ≤ y)
    (nn : 0 ≤ u) (rem : u ≤ mix k u₀ u₁) : AssignedPass s E d y u := by
  have pd := l.pos
  have pe : 0 < E := by have := l.high; grind
  have py : 0 < y := by have := r.spec; have := (mixBound lo hi dec).1; grind
  have pm : 0 < mix k d₀ d₁ := by
    have h := blendLt lo hi pd r.pos
    rw [flatBlend] at h
    exact h
  have f : Falling k y y₀ y₁ := ⟨r.spec,dec,width⟩
  have a : Along k (mix k d₀ d₁) d₀ d₁ :=
    ⟨Rat.le_of_lt pm,Rat.le_of_lt pd,inc,Rat.le_refl⟩
  have b := fallStay k pe
  have c := sevenChord lo hi b b b b a Rat.le_refl f rem l.first r.first
  refine ⟨by grind,ed,py,nn,incrPrice pe py pm pay nn c,?_⟩
  intro m
  have e : mix k ((d₀+E)/2) ((d₁+E)/2) ≤ m := by
    unfold m mix
    unfold mix at pay
    grind
  exact midChord lo hi (by grind) (by grind) e f rem l.mid r.mid

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.AssignedPass.chord
