/- Derived from CapShort.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760CapBasics
noncomputable section
open Classical Private617
namespace FixGraph.Front.Replacement
set_option maxHeartbeats 2500000
set_option maxRecDepth 60000

/-- The sparse threshold survives affine interpolation between two tested pads. -/
theorem sparseChord {t A e w V p q : Rat}
    (goodW : A < 2*(p-e)*(1-w-p))
    (goodV : A < 2*(q-e)*(1-V-q))
    (pq : p ≤ q) (wv : w ≤ V)
    (lo : 0 ≤ t) (hi : t ≤ 1) :
    A < 2*(mix t p q-e)*(1-mix t w V-mix t p q) := by
  have b := blendLt lo hi goodW goodV
  have f := mixProduct lo hi (show 2*(p-e) ≤ 2*(q-e) by grind)
    (show 1-V-q ≤ 1-w-p by grind)
  unfold mix at *
  grind

theorem shortPrefix {A e w V p q a h m z C c : Rat}
    (goodW : A < 2*(p-e)*(1-w-p))
    (goodV : A < 2*(q-e)*(1-V-q))
    (pq : p ≤ q) (wv : w < V) (openV : 0 < 1-V-q)
    (lo : w ≤ z) (hi : z ≤ V) (zp : 0 ≤ z)
    (cap : a ≤ A) (nn : 0 ≤ a) (hh : 0 ≤ h) (hm : h ≤ m)
    (cp : 0 ≤ C) (u : 0 ≤ c)
    (k0 : A*(w+p) ≤ C*w*(1-w-p))
    (k1 : A*(V+q) ≤ C*V*(1-V-q))
    (s0 : w+p ≤ c*w)
    (s1 : V+q ≤ c*V)
    (pay : ∀ d : Rat, 0 < 1-z-d → A < 2*(d-e)*(1-z-d) → (h+a)*(1-z-d) ≤ a) :
    h ≤ z*C ∧ h ≤ z*(c*(a+m)) := by
  obtain ⟨t,l,r,tz⟩ := qInterp wv lo hi
  let d := mix t p q
  have bound : d ≤ q := by
    have e1 := blendLe l r pq (Rat.le_refl (a:=q))
    unfold d mix
    unfold mix at e1
    grind
  have s : 0 < 1-z-d := by grind
  have test := sparseChord goodW goodV pq (Rat.le_of_lt wv) l r
  rw [tz] at test
  have b := pay d s test
  have linear : z+d ≤ c*z := by
    have x := blendLe l r s0 s1
    rw [←tz]
    unfold d mix
    unfold mix at x
    grind
  have lim : A*(z+d) ≤ C*z*(1-z-d) := by
    have x := blendCap l r (Rat.le_of_lt wv) (show 1-V-q ≤ 1-w-p by grind)
      cp k0 k1
    rw [tz] at x
    have y : mix t (1-w-p) (1-V-q) = 1-z-d := by
      unfold d mix
      unfold mix at tz
      grind
    have u1 : mix t (A*(w+p)) (A*(V+q)) = A*(z+d) := by
      rw [←tz]
      unfold d mix
      grind
    rwa [u1,y] at x
  constructor
  · apply canR s
    by_cases q0 : 0 ≤ z+d
    · have g := Rat.mul_le_mul_of_nonneg_right cap q0
      grind
    · have g := Rat.mul_nonneg nn (show 0 ≤ -(z+d) by grind)
      have c0 := Rat.mul_nonneg (Rat.mul_nonneg zp cp) (Rat.le_of_lt s)
      grind
  · have g := Rat.mul_le_mul_of_nonneg_right linear (show 0 ≤ h+a by grind)
    have y := Rat.mul_le_mul_of_nonneg_right hm (Rat.mul_nonneg u zp)
    grind

end FixGraph.Front.Replacement
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.shortPrefix
