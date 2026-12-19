/- Derived from CutEnds.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760CapBasics
import LowTry1760MixPrice

noncomputable section
open Classical Private617
namespace FixGraph.Front.Inversion
open FixGraph.Front.Replacement
set_option maxHeartbeats 4200000
set_option maxRecDepth 64000

def cutCost (a K x e j c u d : Rat) :=
  let total := j+c*(1+d-u)
  max (sq x) (sq (max 0 (-d)+a*total)-j*sq a)+e*(sq (K+total)-(K+j))

private theorem maxCut {x y z : Rat} (a : x≤z) (b : y≤z) : max x y ≤ z := by
  change (if x≤y then y else x) ≤ z
  split <;> assumption

private theorem mixMaxCut {t p q r s x y : Rat}
    (lo : 0 ≤ t) (hi : t ≤ 1) (a : x ≤ mix t p q) (b : y ≤ mix t r s) :
    max x y ≤ mix t (max p r) (max q s) :=
  maxCut (Rat.le_trans a (blendLe lo hi (maxBoth p r).1 (maxBoth q s).1))
    (Rat.le_trans b (blendLe lo hi (maxBoth p r).2 (maxBoth q s).2))

private theorem sqCut {t p q : Rat}
    (lo : 0 ≤ t) (hi : t ≤ 1) : sq (mix t p q) ≤ mix t (sq p) (sq q) := by
  have := Rat.mul_nonneg (Rat.mul_nonneg lo (show 0≤1-t by grind)) (qSquare (p-q))
  unfold mix sq
  grind

/-- Only the interpolated total needs a nonnegative sign. The two extrapolated
totals may have either sign. -/
private theorem riseCut {t a b x p q d y : Rat}
    (lo : 0 ≤ t) (hi : t ≤ 1) (pa : 0 ≤ a) (pb : 0 ≤ b)
    (eb : b = mix t p q) (ed : d = mix t x y) :
    sq (max 0 (-d)+a*b) ≤
      mix t (sq (max 0 (-x)+a*p)) (sq (max 0 (-y)+a*q)) := by
  have up := mixMaxCut (p:=0) (q:=0) (r:=-x) (s:=-y) (x:=0) (y:=-d) lo hi
    (by unfold mix; grind) (by rw [ed]; unfold mix; grind)
  have bound : max 0 (-d)+a*b ≤ mix t (max 0 (-x)+a*p) (max 0 (-y)+a*q) := by
    rw [eb]
    unfold mix at *
    grind
  have nn : 0 ≤ max 0 (-d)+a*b := by
    have hn := (maxBoth 0 (-d)).1
    have hp := Rat.mul_nonneg pa pb
    grind
  apply Rat.le_trans _ (sqCut lo hi)
  unfold sq
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left bound nn)
    (Rat.mul_le_mul_of_nonneg_right bound (Rat.le_trans nn bound))

/-- Simultaneous interpolation in signed deficit and the linear replacement
budget, before the minimization with the global budget. -/
theorem cutEnds (a K x e j c u : Rat) {d η : Rat}
    (lo : -η ≤ d) (hi : d ≤ x) (pe : 0 ≤ e)
    (t : 0 ≤ j+c*(1+d-u)) (pa : 0 ≤ a) :
    cutCost a K x e j c u d ≤
      max (cutCost a K x e j c u (-η)) (cutCost a K x e j c u x) := by
  let C := cutCost a K x e j c u
  have ends := maxBoth (C (-η)) (C x)
  by_cases eq : d=x
  · rw [eq]
    exact ends.2
  obtain ⟨k,l,h,ed⟩ := qInterp (show -η<x by grind) lo hi
  let z := fun r : Rat => j+c*(1+r-u)
  let U := fun r : Rat => sq (max 0 (-r)+a*z r)-j*sq a
  have ez : z d = mix k (z (-η)) (z x) := by
    rw [←ed]
    unfold z mix
    grind
  have up := riseCut l h pa t ez ed.symm
  have upper := mixMaxCut (p:=sq x) (q:=sq x) (r:=U (-η)) (s:=U x) (x:=sq x) (y:=U d)
    l h (by unfold mix; grind) (by unfold U; unfold z mix at *; grind)
  have ks : K + z d = mix k (K+z (-η)) (K+z x) := by
    rw [ez]
    unfold mix
    grind
  have kb : sq (K+z d) ≤ mix k (sq (K+z (-η))) (sq (K+z x)) := by
    rw [ks]
    exact sqCut l h
  have price := Rat.mul_le_mul_of_nonneg_left kb pe
  have first : C d ≤ mix k (C (-η)) (C x) := by
    unfold C cutCost
    unfold U at upper
    unfold z at upper price
    unfold mix at upper price ⊢
    grind
  apply Rat.le_trans first
  have top := blendLe l h ends.1 ends.2
  unfold mix at top ⊢
  unfold C at top ⊢
  grind

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.cutEnds
