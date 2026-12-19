/- Derived from Endpoints.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760SecantGap
noncomputable section
open Classical
namespace FixGraph.Front
set_option maxHeartbeats 3200000
variable {V : Type} [Space V]
variable {G : Graph V} {P A B W : V → Prop} {r : Int} {i : V}

open Private617
variable {C : Type} [Space C] {k : Int}

def mix (t x y : Rat) := (1-t)*x + t*y

private theorem mixMon {t x y a b : Rat} (lo : 0≤t) (hi : t≤1)
    (u : x≤a) (v : y≤b) : mix t x y ≤ mix t a b := by
  have p := Rat.mul_le_mul_of_nonneg_left u (show 0≤1-t by grind)
  have q := Rat.mul_le_mul_of_nonneg_left v lo
  unfold mix;grind

private theorem mixStrict {t x y a b : Rat} (lo : 0≤t) (hi : t≤1)
    (u : x<a) (v : y<b) : mix t x y < mix t a b := by
  by_cases z : t=0
  · rw [z];unfold mix;grind
  have p := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt u) (show 0≤1-t by grind)
  have q := (Rat.mul_lt_mul_right (c:=t) (show 0<t by grind)).mpr v
  unfold mix;grind

private theorem sqMix (x y : Rat) {t : Rat} (lo : 0≤t) (hi : t≤1) :
    sq (mix t x y) ≤ mix t (sq x) (sq y) := by
  have e : 0 ≤ (x-y)*(x-y) := by
    by_cases p : x≤y
    · have q : 0 ≤ y-x := by grind
      have := Rat.mul_nonneg q q;grind
    have q : 0 ≤ x-y := by grind
    exact Rat.mul_nonneg q q
  have := Rat.mul_nonneg (Rat.mul_nonneg lo (show 0≤1-t by grind)) e
  unfold mix sq;grind

private theorem maxRat (x y : Rat) :
    x ≤ max x y ∧ y ≤ max x y ∧ (max x y=x ∨ max x y=y) := by
  change x ≤ (if x≤y then y else x) ∧ y ≤ (if x≤y then y else x) ∧
     ((if x≤y then y else x)=x ∨ (if x≤y then y else x)=y)
  split <;> grind

private theorem mixMax {t a b c d y z : Rat} (lo : 0 ≤ t) (hi : t ≤ 1)
    (p : y ≤ mix t a c) (q : z ≤ mix t b d) :
    max y z ≤ mix t (max a b) (max c d) := by
  have e := maxRat a b
  have f := maxRat c d
  have g := (maxRat y z).2.2
  rcases g with g|g
  · rw [g];exact Rat.le_trans p (mixMon lo hi e.1 f.1)
  · rw [g];exact Rat.le_trans q (mixMon lo hi e.2.1 f.2.1)

private theorem errMix {t e : Rat} (lo : 0≤t) (hi : t≤1) (he : 0≤e)
    (L a n c u x y : Rat) :
    atEnd L e a n c (mix t x y) u ≤ mix t (atEnd L e a n c x u) (atEnd L e a n c y u) := by
  let z := fun d => L*c*(1+d-u)
  have aa : mix t x y-a*z (mix t x y) = mix t (x-a*z x) (y-a*z y) := by unfold z mix;grind
  have bb : n+z (mix t x y) = mix t (n+z x) (n+z y) := by unfold z mix;grind
  have p := mixMax lo hi (sqMix x y lo hi) (sqMix (x-a*z x) (y-a*z y) lo hi)
  have q := Rat.mul_le_mul_of_nonneg_left (sqMix (n+z x) (n+z y) lo hi) he
  rw [←aa] at p
  rw [←bb] at q
  change max (sq (mix t x y)) (sq (mix t x y-a*z (mix t x y))) + e*(sq (n+z (mix t x y))-n)
    ≤ mix t (max (sq x) (sq (x-a*z x)) + e*(sq (n+z x)-n))
            (max (sq y) (sq (y-a*z y)) + e*(sq (n+z y)-n))
  unfold mix at *
  grind

private theorem floorMix {t : Rat} (lo : 0 ≤ t) (hi : t ≤ 1) (n e x y : Rat) :
    mix t (floorQ n e x) (floorQ n e y) ≤ floorQ n e (mix t x y) := by
  have := sqMix x y lo hi
  unfold floorQ; unfold mix at *
  grind

def testGap (k L e d J : Rat) : Prop := (1+k/2)*J < (L-1)*floorQ k e d

theorem intervalTest {t e n L : Rat} (lo : 0≤t) (hi : t≤1) (he : 0≤e)
    (hn : 1≤n) (hl : 2≤L) {a c u x y : Rat}
    (p : testGap n L e x (atEnd L e a n c x u))
    (q : testGap n L e y (atEnd L e a n c y u)) :
    testGap n L e (mix t x y) (atEnd L e a n c (mix t x y) u) := by
  unfold testGap at *
  have left := Rat.mul_le_mul_of_nonneg_left (errMix lo hi he L a n c u x y)
      (show 0 ≤ 1+n/2 by grind)
  have right := Rat.mul_le_mul_of_nonneg_left (floorMix lo hi n e x y)
      (show 0 ≤ L-1 by grind)
  have := mixStrict lo hi p q
  unfold mix at *
  grind

end FixGraph.Front
set_option pp.fullNames true in
#print axioms FixGraph.Front.intervalTest
