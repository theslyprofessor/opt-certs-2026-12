import Init

/-!
Algebra of the high-miss bound and owner caps, in rational units.
P bounds the product p of the two deficits. W and the densities
appearing below are ordinary rational upper bounds, not real roots.
-/
namespace Private617.Rank
set_option maxHeartbeats 2800000

private theorem sq0 (x : Rat) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  have n : 0 ≤ -x := by grind
  have := Rat.mul_nonneg n n
  grind

/-- No irrational square root of a crossing mass is needed. Each high
    owner has slope (x-u)/(1-x-y) in (0,1]. -/
theorem highPoint {x y u : Rat}
    (pu : 0 ≤ u) (l : u < x) (size : 3*x ≤ 1)
    (product : x*y ≤ u*(1-u)) :
    0 < 1-x-y ∧ x-u ≤ 1-x-y := by
  have m := Rat.mul_nonneg (show 0 ≤ 1-2*x-u by grind) (show 0 ≤ x-u by grind)
  have n : x-u ≤ 1-x-y := by
    apply Rat.le_of_mul_le_mul_left _ (show 0 < x by grind)
    grind
  grind

/-- A nonempty high group necessarily has positive deficit product. -/
theorem highPositive {x y u ε p c : Rat}
    (a : 0 ≤ u) (b : u < x) (d : x ≤ y)
    (low : ε ≤ u*u) (lo : x*y ≤ c) (hi : c ≤ p+ε) :
    0 < p ∧ ε < c := by
  have z := Rat.mul_pos (show 0 < x-u by grind) (show 0 < x+u by grind)
  have m := Rat.mul_le_mul_of_nonneg_left d (show 0 ≤ x by grind)
  grind

/-- The numerator of the rate bound on the two pieces. -/
theorem rateQuarter (u w W : Rat) : 4*(w-u)*(W-w) ≤ (W-u)*(W-u) := by
  have := sq0 (W+u-2*w)
  grind

theorem rateNinth {u w W : Rat} (lo : u+2*W ≤ 3*w) (hi : w ≤ W) :
    9*(w-u)*(W-w) ≤ 2*(W-u)*(W-u) := by
  have := Rat.mul_nonneg (show 0 ≤ 3*w-u-2*W by grind)
    (show 0 ≤ 3*w-2*u-W by grind)
  grind

/-- H is the right endpoint for the increasing ratio on a piece. The
    check is made without division. Take a=4,b=1 or a=9,b=2. -/
theorem rateEnvelope {u w W H P K a b : Rat}
    (pa : 0 < a) (pb : 0 ≤ b) (pp : 0 ≤ P) (pk : 0 ≤ K)
    (pw : 0 ≤ w) (wh : w ≤ H) (bound : w ≤ W)
    (piece : a*(w-u)*(W-w) ≤ b*(W-u)*(W-u))
    (test : b*(W-u)*(W-u)*(W+H) ≤ a*K*P*(1-2*H)) :
    (w-u)*(W*W-w*w) ≤ K*P*(1-2*w) := by
  have v := Rat.mul_le_mul_of_nonneg_right piece (show 0 ≤ W+w by grind)
  have g := Rat.mul_le_mul_of_nonneg_left (show W+w ≤ W+H by grind)
    (Rat.mul_nonneg pb (sq0 (W-u)))
  have h := Rat.mul_le_mul_of_nonneg_left (show 1-2*H ≤ 1-2*w by grind)
    (Rat.mul_nonneg (Rat.mul_nonneg (Rat.le_of_lt pa) pk) pp)
  apply Rat.le_of_mul_le_mul_left _ pa
  grind

/-- Passing from the envelope maximum to the actual pair of deficits. -/
theorem rateTransfer {u w W P p K ε : Rat}
    (pp : 0 ≤ p) (pu : u ≤ w) (cap : p ≤ P) (pos : 0 < P)
    (pw : ε ≤ w*w) (top : P+ε ≤ W*W)
    (rate : (w-u)*(W*W-w*w) ≤ K*P*(1-2*w)) :
    (w-u)*(p+ε-w*w) ≤ p*K*(1-2*w) := by
  have g := Rat.mul_nonneg (show 0 ≤ P-p by grind) (show 0 ≤ w*w-ε by grind)
  have h := Rat.mul_le_mul_of_nonneg_left top pp
  have f : P*(p+ε-w*w) ≤ p*(W*W-w*w) := by grind
  have n := Rat.mul_le_mul_of_nonneg_left f (show 0 ≤ w-u by grind)
  have b := Rat.mul_le_mul_of_nonneg_left rate pp
  apply Rat.le_of_mul_le_mul_left _ pos
  grind

/-- Pick the high owner with greatest slope R. At its two misses x,y
    the ratio is worst for y=x. Here c is the actual crossing mass.
    The input rate is exactly rateTransfer above with w=x. -/
theorem rateOwner {x y u c p K ε R : Rat}
    (pu : 0 ≤ u) (l : u < x) (d : x ≤ y) (size : 3*x ≤ 1)
    (product : x*y ≤ c) (cap : c ≤ p+ε) (top : p+ε ≤ u*(1-u))
    (slope : R*(1-x-y) = x-u)
    (rate : (x-u)*(p+ε-x*x) ≤ p*K*(1-2*x)) :
    0 ≤ R ∧ R ≤ 1 ∧ R*(p+ε-c) ≤ p*K := by
  have h := highPoint pu l size (Rat.le_trans product (Rat.le_trans cap top))
  have rp : 0 ≤ R := Rat.le_of_mul_le_mul_right (by grind) h.1
  have ru : R ≤ 1 := Rat.le_of_mul_le_mul_right (by grind) h.1
  refine ⟨rp,ru,?_⟩
  have g := Rat.mul_nonneg (show 0 ≤ x-u by grind) (show 0 ≤ 1-x-u by grind)
  have q : p+ε ≤ x*(1-x) := by grind
  have v := Rat.mul_nonneg (show 0 ≤ x*(1-x)-(p+ε) by grind)
    (show 0 ≤ y-x by grind)
  have w := Rat.mul_le_mul_of_nonneg_right product (show 0 ≤ 1-2*x by grind)
  have j : (p+ε-c)*(1-2*x) ≤ (1-x-y)*(p+ε-x*x) := by grind
  have z := Rat.mul_le_mul_of_nonneg_left j rp
  rw [← Rat.mul_assoc R (1-x-y),slope] at z
  apply Rat.le_of_mul_le_mul_right _ (show 0 < 1-2*x by grind)
  grind

/-- Excess high-miss charge A is at most a product term plus the exact
    saving V within the disjoint support group. B sums 1-x-y. -/
theorem rateGroup {A B V R c p K ε : Rat}
    (pos : 0 ≤ V) (lo : 0 ≤ R) (hi : R ≤ 1)
    (sum : A ≤ R*B) (quota : B ≤ p+ε-c+V)
    (rate : R*(p+ε-c) ≤ p*K) :
    A ≤ p*K+V := by
  have h := Rat.mul_le_mul_of_nonneg_left quota lo
  have q := Rat.mul_le_mul_of_nonneg_right hi pos
  grind

/-- Concavity excludes the large-root branch, including the equality
    case at the lower test point. -/
private theorem ownerBelow {B o m V R : Rat}
    (ov : o ≤ V) (owner : (2*B-o)*o ≤ R)
    (mcap : R ≤ (2*B-m)*m) (endcap : R < (2*B-V)*V) : o ≤ m := by
  apply Classical.byContradiction
  intro no
  have p : 0 < o-m := by grind
  have q : 0 ≤ V-o := by grind
  have w : 0 < V-m := by grind
  have a := Rat.mul_pos p (show 0 < (2*B-V)*V-R by grind)
  have b := Rat.mul_nonneg q (show 0 ≤ (2*B-m)*m-R by grind)
  have c := Rat.mul_nonneg (Rat.le_of_lt w) (Rat.mul_nonneg (Rat.le_of_lt p) q)
  have h := Rat.mul_le_mul_of_nonneg_left owner (Rat.le_of_lt w)
  grind

/-- Simultaneous absolute and per-deficit caps. The strict endpoint test
    at V is essential. A model satisfying just the lower cap need not
    exclude the other root. -/
theorem ownerCaps {o d q B K m V f : Rat}
    (pp : 0 < q) (nonneg : 0 ≤ d) (bound : d ≤ q) (op : 0 ≤ o) (ov : o ≤ V)
    (pk : 0 ≤ K) (up : m < 2*B) (ratio : m ≤ f*q)
    (owner : (2*B-o)*o ≤ 2*(1+K)*d)
    (mcap : 2*(1+K)*q ≤ (2*B-m)*m)
    (endcap : 2*(1+K)*q < (2*B-V)*V) :
    o ≤ m ∧ o ≤ f*d := by
  have u := Rat.mul_le_mul_of_nonneg_left bound (show 0 ≤ 2*(1+K) by grind)
  have h := ownerBelow ov (Rat.le_trans owner u) mcap endcap
  refine ⟨h, ?_⟩
  have l := Rat.mul_le_mul_of_nonneg_right (show 2*B-m ≤ 2*B-o by grind) op
  have ll := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans l owner) (Rat.le_of_lt pp)
  have g := Rat.mul_le_mul_of_nonneg_right mcap nonneg
  have v : o*q ≤ m*d := by
    apply Rat.le_of_mul_le_mul_left _ (show 0 < 2*B-m by grind)
    grind
  have z := Rat.mul_le_mul_of_nonneg_right ratio nonneg
  apply Rat.le_of_mul_le_mul_right _ pp
  grind

end Private617.Rank
#print axioms Private617.Rank.highPoint
#print axioms Private617.Rank.highPositive
#print axioms Private617.Rank.rateQuarter
#print axioms Private617.Rank.rateNinth
#print axioms Private617.Rank.rateEnvelope
#print axioms Private617.Rank.rateTransfer
#print axioms Private617.Rank.rateGroup
#print axioms Private617.Rank.ownerCaps
