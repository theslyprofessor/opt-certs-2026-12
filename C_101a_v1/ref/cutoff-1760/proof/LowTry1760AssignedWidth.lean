/- Derived from AssignedWidth.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760HeavyPool
import LowTry1760CapBasics

/-! The smallest heavy list for a prescribed vertex outside W. Neither the
    contact threshold nor the short-list price is assumed attained. -/
noncomputable section
open Classical
namespace FixGraph.Front.Extension
open Inversion Replacement
set_option maxHeartbeats 3600000
variable {σ e ρ t v R U h η f L D k : Rat}

/-- Clearing the positive denominator makes the superlevel set an interval.
    Here R is fixed, even though the price depends on t. -/
theorem widthInside (ep : e < 2*σ) (l : σ ≤ t) (r : t ≤ v)
    (left : σ + R/(2*σ-e) ≤ k) (right : v + R/(2*v-e) ≤ k) :
    t + R/(2*t-e) ≤ k := by
  have a : R/(2*σ-e)*(2*σ-e) = R := Rat.div_mul_cancel (by grind)
  have b : R/(2*v-e)*(2*v-e) = R := Rat.div_mul_cancel (by grind)
  have c : R/(2*t-e)*(2*t-e) = R := Rat.div_mul_cancel (by grind)
  apply Rat.le_of_mul_le_mul_right _ (show 0 < 2*t-e by grind)
  by_cases p : 2*(σ+t) ≤ 2*k+e
  · have i := Rat.mul_le_mul_of_nonneg_right left (show 0 ≤ 2*σ-e by grind)
    have j := Rat.mul_nonneg (show 0 ≤ t-σ by grind) (show 0 ≤ 2*k+e-2*(σ+t) by grind)
    grind
  have i := Rat.mul_le_mul_of_nonneg_right right (show 0 ≤ 2*v-e by grind)
  have j := Rat.mul_nonneg (show 0 ≤ v-t by grind) (show 0 ≤ 2*(t+v)-2*k-e by grind)
  grind

theorem widthService (pt : e < 2*t) (hp : 0 ≤ h) (hq : h ≤ η)
    (budget : R ≤ U+h) (lost : f ≤ D-h)
    (lo : L ≤ 1-t-e-U/(2*t-e)-D)
    (hi : L ≤ 1-t-e-(U+η)/(2*t-e)+η-D) :
    t+R/(2*t-e) ≤ 1-e-f-L := by
  have a : R/(2*t-e)*(2*t-e) = R := Rat.div_mul_cancel (by grind)
  have b : U/(2*t-e)*(2*t-e) = U := Rat.div_mul_cancel (by grind)
  have c : (U+η)/(2*t-e)*(2*t-e) = U+η := Rat.div_mul_cancel (by grind)
  have p : 0 < 2*t-e := by grind
  have m := Rat.mul_le_mul_of_nonneg_right lost (Rat.le_of_lt p)
  apply Rat.le_of_mul_le_mul_right _ p
  by_cases o : 1 ≤ 2*t-e
  · have i := Rat.mul_le_mul_of_nonneg_right lo (Rat.le_of_lt p)
    have j := Rat.mul_nonneg hp (show 0 ≤ 2*t-e-1 by grind)
    grind
  have i := Rat.mul_le_mul_of_nonneg_right hi (Rat.le_of_lt p)
  have j := Rat.mul_nonneg (show 0 ≤ η-h by grind) (show 0 ≤ 1-(2*t-e) by grind)
  grind

def lowPrice (σ e η U D v : Rat) :=
  min (min (1-σ-e-(U+η)/(2*σ-e)) (1-v-e-(U+η)/(2*v-e))+η)
      (1-v-e-U/(2*v-e))-D

theorem widthLow (pp : e < 2*σ) (ps : 2*σ-e ≤ 1) (r : σ ≤ v)
    (hp : 0 ≤ h) (hq : h ≤ η) (budget : R ≤ U+h) (lost : f ≤ D-h) :
    σ+R/(2*σ-e) ≤ 1-e-f-lowPrice σ e η U D v ∧
    v+R/(2*v-e) ≤ 1-e-f-lowPrice σ e η U D v := by
  have p := minCaps (1-σ-e-(U+η)/(2*σ-e)) (1-v-e-(U+η)/(2*v-e))
  have q := minCaps (min (1-σ-e-(U+η)/(2*σ-e)) (1-v-e-(U+η)/(2*v-e))+η)
        (1-v-e-U/(2*v-e))
  unfold lowPrice
  constructor
  · have a : (U+η)/(2*σ-e)*(2*σ-e) = U+η := Rat.div_mul_cancel (by grind)
    have b : U/(2*σ-e)*(2*σ-e) = U := Rat.div_mul_cancel (by grind)
    have w := Rat.mul_nonneg (show 0 ≤ η by grind) (show 0 ≤ 1-(2*σ-e) by grind)
    have c : U/(2*σ-e)+η ≤ (U+η)/(2*σ-e) :=
      Rat.le_of_mul_le_mul_right (by grind) (show 0 < 2*σ-e by grind)
    exact widthService pp hp hq budget lost (by grind) (by grind)
  · exact widthService (by grind) hp hq budget lost (by grind) (by grind)

variable {V : Type} [Space V] {G : Graph V} {H : V → V → Prop} {i x : V}
variable {F : V → Rat} {γ : Rat}

theorem outsideWidth (pp : e < 2*σ) (ps : 2*σ-e ≤ 1) (r : σ ≤ v)
    (hp : 0 ≤ h) (hq : h ≤ η) (budget : surplus G H ρ i ≤ U+h) (lost : f ≤ D-h)
    (ep : ρ ≤ e) (np : 0 ≤ e)
    (eq : γ=drift H ρ i+surplus G H ρ i/(2*σ-e)+e/2)
    (a : Earned G (H i) (H i) ρ (σ+γ) σ (2*(γ-drift H ρ i)-ρ) (σ-e/2) F)
    (out : ¬ H i x) (upper : F x ≤ v) :
    lowPrice σ e η U D v ≤ missed G (H i) ρ x - f := by
  obtain ⟨u,w⟩ := widthLow pp ps r hp hq budget lost
  have p := touchEq G (H i) ρ x
  by_cases b : σ+γ ≤ touches G (H i) ρ x
  · obtain ⟨s,l⟩ := heavyContact ep pp eq a (v:=x) ⟨out,b⟩
    have q := widthInside pp s upper u w
    unfold drift at l
    grind
  unfold drift at eq
  grind

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.outsideWidth
