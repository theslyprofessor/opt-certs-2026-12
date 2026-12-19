import Init

/-!
Rational form of (11)--(14) and the increasing-branch part of (17).
The lambda input below is the linear/quadratic estimate from the
weighted two-endpoint charge. No real square root or numerical probe.
-/
namespace Private617.Rank
set_option maxHeartbeats 2600000

private theorem sqMon {a b : Rat} (p : 0 ≤ a) (h : a ≤ b) : a*a ≤ b*b := by
  have := Rat.mul_nonneg (show 0 ≤ b-a by grind) (show 0 ≤ a+b by grind)
  grind

private theorem sqPos (x : Rat) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  have n : 0 ≤ -x := by grind
  have := Rat.mul_nonneg n n
  grind

/-- Full interval input to the quadratic, allowing the origin. -/
def Envelope (τ A s : Rat) : Prop :=
  ∀ z : Rat, 0 ≤ z → z ≤ A → 2*z*τ-2*z*z ≤ s

theorem envelopeOfScale {τ A s L : Rat}
    (p : 0 ≤ L) (q : L ≤ A)
    (ineq : ∀ k : Rat, 0 ≤ k → k ≤ 1 → 2*k*τ*A-2*k*k*L*L ≤ s) :
    Envelope τ A s := by
  intro z hz hu
  by_cases h : A = 0
  · have h₀ := ineq 0 (by grind) (by grind)
    have ez : z = 0 := by grind
    subst z
    grind
  have a : 0 < A := by grind
  let k := z/A
  have ek : k*A = z := Rat.div_mul_cancel h
  have pl : 0 ≤ k := Rat.le_of_mul_le_mul_right (by grind) a
  have pu : k ≤ 1 := Rat.le_of_mul_le_mul_right (by grind) a
  have cost := ineq k pl pu
  have ck := sqMon (Rat.mul_nonneg pl p) (Rat.mul_le_mul_of_nonneg_left q pl)
  rw [ek] at ck
  have e₁ : 2*k*τ*A = 2*z*τ := by
    rw [← ek]
    grind
  rw [e₁] at cost
  grind

/-- (12) before rounding. The case β>τ is handled by the product of
    the two positive differences between 2A and the quadratic roots. -/
theorem failureBound {τ A s c β : Rat}
    (pa : 0 ≤ A) (pt : 0 < τ) (env : Envelope τ A s)
    (fail : s < c) (cost : c ≤ β*A) :
    τ*τ - max 0 (β-τ)*max 0 (β-τ) ≤ 2*s := by
  by_cases h : τ ≤ 2*A
  · have m := env (τ/2) (by grind) (by grind)
    have := sqPos (max 0 (β-τ))
    grind
  have l := env A pa (Rat.le_refl)
  have u : 2*τ-2*A < β := by
    apply Rat.lt_of_mul_lt_mul_right _ pa
    grind
  have v : τ < β := by grind
  rw [show max 0 (β-τ) = β-τ by grind]
  have g := Rat.mul_nonneg (show 0 ≤ β-2*A by grind)
    (show 0 ≤ β+2*A-2*τ by grind)
  grind

/-- A rounded owner cap can safely improve itself, as in failcap. -/
theorem ownerStep {t o s J K u β v : Rat}
    (h : o ≤ v)
    (low : (t-o)*(t-o) - max 0 (β-(t-o))*max 0 (β-(t-o)) ≤ 2*s)
    (high : 2*s ≤ 2*J*(1+K)-2*(1-u)*o+o*o) :
    2*(1-u-t)*o ≤ 2*J*(1+K) + max 0 (β+v-t)*max 0 (β+v-t)-t*t := by
  have a : max 0 (β-(t-o)) ≤ max 0 (β+v-t) := by grind
  have q := sqMon (show 0 ≤ max 0 (β-(t-o)) by grind) a
  grind

theorem failureAtCap {t A s c β o v : Rat}
    (pa : 0 ≤ A) (env : Envelope (t-o) A s)
    (fail : s < c) (cost : c ≤ β*A) (hs : 0 ≤ s) (bound : o ≤ v) :
    let u := max 0 (t-v)
    max 0 (u*u - max 0 (β-u)*max 0 (β-u)) ≤ 2*s := by
  dsimp only
  by_cases h : t ≤ v
  · rw [show max 0 (t-v) = 0 by grind]
    have := sqPos (max 0 (β-0))
    grind
  rw [show max 0 (t-v) = t-v by grind]
  have f := failureBound pa (show 0 < t-o by grind) env fail cost
  have l := sqMon (show 0 ≤ t-v by grind) (show t-v ≤ t-o by grind)
  have r := sqMon (show 0 ≤ max 0 (β-(t-o)) by grind)
    (show max 0 (β-(t-o)) ≤ max 0 (β-(t-v)) by grind)
  grind

/-- If the discriminant is strictly positive, any certified rational lower
    square-root estimate gives an unconditional credit per incoming unit. -/
theorem priceBound {τ A s r P : Rat}
    (pa : 0 ≤ A) (pt : 0 < τ) (env : Envelope τ A s)
    (rad : 2*s < τ*τ) (root : r*r ≤ τ*τ-2*s) (test : P ≤ τ+r) :
    P*A ≤ s := by
  have h : 2*A < τ := by
    apply Classical.byContradiction
    intro n
    have := env (τ/2) (by grind) (by grind)
    grind
  have l := env A pa Rat.le_refl
  have v : r ≤ τ-2*A := by
    apply Classical.byContradiction
    intro nh
    have := Rat.mul_pos (show 0 < r-(τ-2*A) by grind)
      (show 0 < r+(τ-2*A) by grind)
    grind
  have b := Rat.mul_le_mul_of_nonneg_right (show P ≤ 2*τ-2*A by grind) pa
  grind

/-- Concavity certificate for the two endpoint prices, parameterized by
    a rational mixing weight w. No nonlinear argument from a sampler. -/
theorem priceInterpolation {t J B m o w r₀ r₁ P : Rat}
    (lo : 0 ≤ w) (hi : w ≤ 1) (pos : o = w*m)
    (p₀ : P ≤ t+r₀) (p₁ : P ≤ t-m+r₁)
    (h₀ : r₀*r₀ ≤ t*t-2*J) (h₁ : r₁*r₁ ≤ t*t-2*J+2*(B-t)*m) :
    let r := (1-w)*r₀+w*r₁
    P ≤ t-o+r ∧ r*r ≤ t*t-2*J+2*(B-t)*o := by
  dsimp only
  subst o
  have lc : 0 ≤ 1-w := by grind
  constructor
  · have a := Rat.mul_le_mul_of_nonneg_left p₀ lc
    have b := Rat.mul_le_mul_of_nonneg_left p₁ lo
    grind
  have a := Rat.mul_le_mul_of_nonneg_left h₀ lc
  have b := Rat.mul_le_mul_of_nonneg_left h₁ lo
  have cost := Rat.mul_nonneg (Rat.mul_nonneg lc lo) (sqPos (r₁-r₀))
  grind

end Private617.Rank
#print axioms Private617.Rank.envelopeOfScale
#print axioms Private617.Rank.failureBound
#print axioms Private617.Rank.ownerStep
#print axioms Private617.Rank.failureAtCap
#print axioms Private617.Rank.priceBound
#print axioms Private617.Rank.priceInterpolation
