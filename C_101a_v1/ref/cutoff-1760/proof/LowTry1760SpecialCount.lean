/- Derived from SpecialCount.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760SpecialSquare
noncomputable section
open Classical Private617
namespace FixGraph.Front.Inversion
open FixGraph.Front.Replacement (canR qSquare maxBoth)
set_option maxHeartbeats 6500000

variable {P H l Q i i' j j' ρ e : Rat}

theorem specialCount (ep : 0 ≤ ρ) (eu : ρ ≤ e)
    (pp : 0 ≤ P) (hp : H ≤ sq P)
    (pl : 0 ≤ l) (ul : l ≤ Q) (pi : 0 ≤ i) (ui : i ≤ j)
    (pk : 0 ≤ i') (uk : i' ≤ j') :
    ρ*(sq (P+l+i+i')-H-sq i-sq i') ≤ e*(sq (P+Q+j+j')-H-sq j-sq j') := by
  have nl : H ≤ sq (P+l+i+i')-sq i-sq i' := by
    have a := qSquare l
    have b := Rat.mul_nonneg pp pl
    have c := Rat.mul_nonneg (show 0 ≤ P+l by grind) pi
    have d := Rat.mul_nonneg (show 0 ≤ P+l+i by grind) pk
    unfold sq at *
    grind
  have le : sq (P+l+i+i')-H-sq i-sq i' ≤ sq (P+Q+j+j')-H-sq j-sq j' := by
    have a := Rat.mul_nonneg (show 0 ≤ Q-l by grind) (show 0 ≤ 2*P+l+Q+2*i+2*i' by grind)
    have b := Rat.mul_nonneg (show 0 ≤ j-i by grind) (show 0 ≤ P+Q+i' by grind)
    have c := Rat.mul_nonneg (show 0 ≤ j'-i' by grind) (show 0 ≤ P+Q+j by grind)
    unfold sq
    grind
  exact Rat.le_trans
    (Rat.mul_le_mul_of_nonneg_right eu (show 0 ≤ sq (P+l+i+i')-H-sq i-sq i' by grind))
    (Rat.mul_le_mul_of_nonneg_left le (Rat.le_trans ep eu))

/-- Verification of the heavy count diagonal using only a lower bound
on the number of undistinguished rows. -/
theorem heavyDiag {t u K : Rat} (pt : 0 ≤ t) (pu : 0 ≤ u) (cup : u ≤ 1)
    (k : 2 ≤ K) : 0 ≤ 1+t+u*(K-2) ∧ 1+sq t+sq u*(K-2) ≤ sq (1+t+u*(K-2)) := by
  have s := Rat.mul_nonneg pu (show 0 ≤ K-2 by grind)
  have a := qSquare (u*(K-2))
  have h := Rat.mul_nonneg s (show 0 ≤ 2+2*t-u by grind)
  unfold sq
  grind

variable {T U v a b y z u d η x L land s r h k : Rat}

/-- Scalar transfer of W1 to the price used by the special-list tests.
P,H are the heavy weight sum and diagonal. The two slots may be missing,
represented by zero actual weight and zero actual weighted deficit.
In this case j or j' may still reserve a nonzero budget. -/
theorem specialCost (pv : 0 < v) (eq : v+sq a+sq b=1) (pu : 0 ≤ u)
    (pd : -η ≤ d) (ud : d ≤ x) (pe : 0 ≤ η)
    (pL : 0 ≤ L) (uL : L ≤ land)
    (ps : 0 ≤ s) (us : s ≤ h) (pr : 0 ≤ r) (ur : r ≤ k)
    (ep : 0 ≤ ρ) (eu : ρ ≤ e)
    (pp : 0 ≤ P) (hp : H ≤ sq P)
    (pl : 0 ≤ l) (ul : l ≤ Q) (pi : 0 ≤ i) (ui : i ≤ j)
    (pk : 0 ≤ i') (uk : i' ≤ j')
    (cost : 2*T ≤ 2*U + (sq (u*d-L-s-r+a*y+b*z)-sq y-sq z-sq s-sq r) +
      ρ*(sq (P+l+i+i')-H-sq i-sq i')) :
    T ≤ U + (max (sq (u*x)/v) (sq (u*η+land+h+k)/v-sq h-sq k)
      +e*(sq (P+Q+j+j')-H-sq j-sq j'))/2 := by
  have d₁ := completeShifts pv eq (u*d-L-s-r) y z
  have uv : v ≤ 1 := by
    have w : 0 ≤ sq a := qSquare a
    have q : 0 ≤ sq b := qSquare b
    grind
  have d₂ := specialQuad pv uv pu pd ud pe pL uL ps us pr ur
  have d₃ := specialCount ep eu pp hp pl ul pi ui pk uk
  have half (x : Rat) : x/2*2=x := Rat.div_mul_cancel (by grind)
  have same := half (max (sq (u*x)/v) (sq (u*η+land+h+k)/v-sq h-sq k)
      +e*(sq (P+Q+j+j')-H-sq j-sq j'))
  grind

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.specialCount
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.specialCost
