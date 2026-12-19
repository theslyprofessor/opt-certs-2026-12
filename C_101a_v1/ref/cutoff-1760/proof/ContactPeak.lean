import Bonus

/-! An exact polynomial proof of the single special contact estimate.
    Optimize a quadratic in the actual quota by clipping its vertex. -/
namespace FixGraph.Front.Extension
set_option maxHeartbeats 4100000

variable {x y a b m n u h q p K : Rat}

private theorem squareNN (x : Rat) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  have n : 0 ≤ -x := by grind
  have := Rat.mul_nonneg n n
  grind

private theorem clipOpt (h : Rat) (mq : m ≤ q) (nq : n=min q a) :
    (2*h-m)*(h-a+m/2) ≤ (2*h-n)*(h-a+n/2) := by
  change n=(if q ≤ a then q else a) at nq
  split at nq
  · have t := Rat.mul_nonneg (show 0 ≤ n-m by grind) (show 0 ≤ 2*a-n-m by grind)
    grind
  have t := squareNN (m-a)
  rw [nq]
  grind

/-- h is the actual total credit offset F+δ+a, p the available upper
    bound on h and u the threshold loss λ-λᵢ. -/
theorem contactPeak (rule : rebated m b x y)
    (pm : 0 ≤ m) (mq : m ≤ q) (pu : 0 ≤ u) (big : u < x)
    (b0 : 0 < b) (bu : y+b ≤ h)
    (gap : y-u=h-a+m/2) (nq : n=min q a) (pn : 0 ≤ n) (hp : h ≤ p)
    (slope : K=1-n/(2*p)) :
    0 < h-a+n/2 ∧ x-u ≤ K*(h-a+n/2) := by
  have lx := rule.1
  have inv := rule.2
  have pos : 0 < 2*h := by grind
  have a₁ := Rat.mul_nonneg (show 0 ≤ h-(y+b) by grind) (show 0 ≤ y-x by grind)
  have a₂ := Rat.mul_nonneg pm pu
  have basic : 2*h*(x-u) ≤ (2*h-m)*(h-a+m/2) := by
    rw [←gap]
    grind
  have mpos : m < 2*h := by
    have c := Rat.mul_pos pos (show 0 < x-u by grind)
    apply Classical.byContradiction
    intro bad
    have := Rat.mul_nonneg (show 0 ≤ m-2*h by grind) (show 0 ≤ h-a+m/2 by grind)
    grind
  have high := Rat.le_trans basic (clipOpt h mq nq)
  have yes : 0 < h-a+n/2 := by
    change n=(if q ≤ a then q else a) at nq
    split at nq <;> grind
  have mono := Rat.mul_nonneg pn (Rat.le_of_lt yes)
  have dom : x-u ≤ h-a+n/2 := Rat.le_of_mul_le_mul_left (by grind) pos
  have extra := Rat.mul_nonneg (show 0 ≤ p-h by grind) (show 0 ≤ h-a+n/2-(x-u) by grind)
  have pp : 0 < 2*p := by grind
  have eq : n/(2*p)*(2*p)=n := Rat.div_mul_cancel (by grind)
  have mul := congrArg (fun z => z*(h-a+n/2)) eq
  refine ⟨yes,Rat.le_of_mul_le_mul_left ?_ pp⟩
  rw [slope]
  grind

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.contactPeak
