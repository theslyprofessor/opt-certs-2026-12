import PrivateRows
noncomputable section
open Classical
namespace FixGraph.Front
set_option maxHeartbeats 3200000
variable {r : Int}

def Fits (r e f : Int) :=
  0 ≤ e ∧ 0 ≤ f ∧ (e < r*r → f < 2*r ∧ 4*r*f ≤ 4*e + f*f)

private theorem sqPos (u : Int) : 0 ≤ u*u := by
  by_cases h : u<0
  · have := Int.mul_nonneg (show 0 ≤ -u by omega) (show 0 ≤ -u by omega)
    grind
  exact Int.mul_nonneg (by omega) (by omega)

theorem partFits {s d z : Int} (a : 0 ≤ s) (b : s ≤ d) (c : s*d ≤ z) :
    Fits r (z + r*r - 2*r*s) (d-s) := by
  have p := sqPos (s-r)
  have q := Int.mul_nonneg a (show 0 ≤ d-s by omega)
  refine ⟨by grind,by omega,?_⟩
  intro t
  constructor
  · apply Classical.byContradiction;intro h
    have := Int.mul_nonneg a (show 0 ≤ d-2*r by omega)
    grind
  · have := sqPos (s+d-2*r)
    grind

theorem Fits.combine {e f u v : Int} (h : Fits r e f) (l : Fits r u v) :
    Fits r (e+u) (f+v) := by
  obtain ⟨a,b,p⟩ := h
  obtain ⟨c,d,q⟩ := l
  refine ⟨by omega,by omega,?_⟩
  intro t
  obtain ⟨x,y⟩ := p (by omega)
  obtain ⟨i,j⟩ := q (by omega)
  constructor
  · apply Classical.byContradiction;intro h
    have m := Int.mul_nonneg b (show 0 ≤ 2*r-f by omega)
    have n := Int.mul_nonneg d (show 0 ≤ 2*r-v by omega)
    have o := Int.mul_nonneg (show 0≤2*r by omega) (show 0 ≤ f+v-2*r by omega)
    grind
  · have := Int.mul_nonneg b d;grind

/-- A polynomial consequence of the small root, with the coefficient used by the schedule. -/
theorem Fits.refinePrice {e f : Int} (h : Fits r e f) (small : 10*e < 3*r*r) :
    10*r*r*r*f ≤ 10*r*r*e + 3*e*e := by
  obtain ⟨a,b,t⟩ := h
  have u : 3*r*r=3*(r*r) := by grind
  obtain ⟨x,y⟩ := t (by omega)
  have c : 100*f ≤ 33*r := by
    apply Classical.byContradiction;intro bad
    have := Int.mul_nonneg (show 0 ≤ 100*f-33*r by omega) (show 0 ≤ 367*r-100*f by omega)
    grind
  have z := Int.mul_nonneg b (show 0 ≤ 33*r-100*f by omega)
  have z1 : 0 ≤ 109*e - 100*r*f := by grind
  have z2 := Int.mul_nonneg (show 0 ≤ r by omega) b
  have z3 := Int.mul_nonneg z1 (show 0 ≤ 109*e+100*r*f by grind)
  have z4 := Int.mul_le_mul_of_nonneg_left y (sqPos r)
  have z5 := sqPos e
  grind
end FixGraph.Front
