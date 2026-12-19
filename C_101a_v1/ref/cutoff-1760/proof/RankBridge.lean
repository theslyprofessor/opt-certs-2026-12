import Scalar
import RankEndpoints

/-! Composition from the analytic endpoint envelope to the final rounded
    comparisons. All inputs are explicit. This module contains no graph
    axioms and does not presuppose a successful numerical certificate. -/
namespace Private617.Rank
set_option maxHeartbeats 3200000

theorem rejectDirect {t U s c β o v bound : Rat}
    (pa : 0 ≤ U) (env : Envelope (t-o) U s)
    (cost : c ≤ β*U) (hs : 0 ≤ s) (cap : o ≤ v)
    (high : c ≤ bound)
    (test : let u := max 0 (t-v)
            2*bound ≤ max 0 (u*u-max 0 (β-u)*max 0 (β-u))) :
    c ≤ s := by
  apply Classical.byContradiction
  intro fail
  have h := failureAtCap pa env (show s < c by grind) cost hs cap
  dsimp only at h test
  grind

/-- The rounded interval test with the strict lower slack from the quota.
    n is a lower bound on the endpoint obstruction at the right endpoint.
    s₀ and m₀ are lower bounds at this one interval. -/
theorem rejectSlab {t U s c β o l v n s₀ m₀ : Rat}
    {M S m e D a b θ A L mY mL T err C₀ C₁ X Y : Rat}
    (pa : 0 ≤ U) (env : Envelope (t-o) U s)
    (cost : c ≤ β*U) (hs : 0 ≤ s) (lo : l ≤ o) (hi : o ≤ v)
    (bounds : a ≤ D ∧ D ≤ b)
    (nlow : let u := max 0 (t-v)
            2*n ≤ max 0 (u*u-max 0 (β-u)*max 0 (β-u)))
    (sl : s₀ ≤ max 0 (max (a-v) n)) (ml : m₀ ≤ max 0 (n+l-b))
    (pm : 0 ≤ m₀)
    (row : s = m+D-o) (balance : M = S+s+e-m) (parts : m = mY+mL)
    (pY : 0 ≤ mY) (pL : 0 ≤ mL) (cap : mY ≤ T)
    (credits : M-c ≤ (1-θ)*(S-(A*mY+L*mL)))
    (cross : c ≤ θ*(M+D*(m-s-e))+err)
    (hθ : 0 ≤ θ) (lt : θ < 1) (hd : 0 ≤ D) (pe : 0 < e)
    (ct : 0 ≤ C₀) (cl : C₀ ≤ 1-θ+θ*a) (cu : 1-θ+θ*b ≤ C₁)
    (xp : 0 ≤ X) (xv : X ≤ (1-θ)*min A L-C₁)
    (yp : 0 ≤ Y) (yv : Y ≤ (1-θ)*max 0 (L-A))
    (test : err ≤ C₀*s₀+X*m₀+Y*max 0 (m₀-T)) :
    c ≤ s := by
  apply Classical.byContradiction
  intro fail
  have h := failureAtCap pa env (show s < c by grind) cost hs hi
  dsimp only at nlow h
  have sn : n ≤ s := by grind
  have sm : 0 ≤ m := by grind
  have lowerS : s₀ ≤ s := by grind
  have lowerM : m₀ ≤ m := by grind
  have h₁ := Rat.mul_le_mul_of_nonneg_left bounds.1 hθ
  have h₂ := Rat.mul_le_mul_of_nonneg_left bounds.2 hθ
  have c₀ : C₀ ≤ 1-θ+θ*D := by grind
  have c₁ : 1-θ+θ*D ≤ C₁ := by grind
  have weak := slab (t:=T) ct c₀ c₁ lowerM lowerS pm hs xp xv yp yv
  have strong := finalObstruction balance parts pY pL cap credits cross hθ lt hd pe
  exact (Rat.lt_iff_le_and_not_ge.mp strong).2 (Rat.le_trans test weak)

/-- The ordinary price from the rational radicands at both endpoints.
    r₀,r₁ are just certified lower square-root estimates. -/
theorem ordinaryPrice {t J B m o w r₀ r₁ P A s : Rat}
    (lo : 0 ≤ w) (hi : w ≤ 1) (pos : o = w*m)
    (p₀ : P ≤ t+r₀) (p₁ : P ≤ t-m+r₁)
    (h₀ : r₀*r₀ ≤ t*t-2*J) (h₁ : r₁*r₁ ≤ t*t-2*J+2*(B-t)*m)
    (test : 2*J < t*t) (guard : t ≤ B) (po : 0 ≤ o) (sm : o < t)
    (charge : 2*s ≤ 2*J-2*B*o+o*o)
    (pa : 0 ≤ A) (env : Envelope (t-o) A s) :
    P*A ≤ s := by
  obtain ⟨pr,rt⟩ := priceInterpolation lo hi pos p₀ p₁ h₀ h₁
  have g := Rat.mul_nonneg (show 0 ≤ B-t by grind) po
  apply priceBound pa (show 0 < t-o by grind) env _ _ pr
  · grind
  · grind

end Private617.Rank
#print axioms Private617.Rank.rejectDirect
#print axioms Private617.Rank.rejectSlab
#print axioms Private617.Rank.ordinaryPrice
