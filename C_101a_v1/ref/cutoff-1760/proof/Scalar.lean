import Init

/-!
Arithmetic at the final receiver in the two-coordinate certificate.
All variables denote rational masses, prices or upper/lower bounds.
There are no analytic square roots in these implications.
-/
namespace Private617.Rank
set_option maxHeartbeats 2400000

/-- The principal part of a crossing is a convex combination. -/
theorem principal {m s D d o : Rat}
    (hm : 0 ≤ m) (hs : 0 ≤ s) (hd : 0 ≤ D) (hu : D ≤ 1)
    (balance : s = m + d - o) :
    0 ≤ m + D * (d - o) := by
  subst s
  have := Rat.mul_nonneg (show 0 ≤ 1-D by grind) hm
  have := Rat.mul_nonneg hd hs
  grind

/-- Apply one slope to the light class and a different slope to the second row.
    H is an upper bound on its nonnegative principal crossing. -/
theorem aggregateCrossing {c cY cL wY wL H θ θY fY fL B : Rat}
    (sum : c = cY+cL) (p : B = wY+wL)
    (y : cY ≤ θY*wY+fY) (l : cL ≤ θ*wL+fL)
    (pos : 0 ≤ wY) (cap : wY ≤ H) :
    c ≤ θ*B + (fY+fL+max 0 (θY-θ)*H) := by
  subst B c
  by_cases h : θY ≤ θ
  · rw [show max 0 (θY-θ) = 0 by grind]
    have := Rat.mul_nonneg (show 0 ≤ θ-θY by grind) pos
    grind
  rw [show max 0 (θY-θ) = θY-θ by grind]
  have := Rat.mul_nonneg (show 0 ≤ θY-θ by grind) (show 0 ≤ H-wY by grind)
  grind

/-- (19) to (20). mY can use at most the second row's actual slack.
    t is any upper bound on the amount mY, e.g. y/A rounded upward. -/
theorem priceSplit {A L m mY mL t : Rat}
    (parts : m = mY+mL) (pY : 0 ≤ mY) (pL : 0 ≤ mL) (cap : mY ≤ t) :
    min A L*m + max 0 (L-A) * max 0 (m-t) ≤ A*mY+L*mL := by
  by_cases h : L ≤ A
  · rw [show min A L = L by grind, show max 0 (L-A) = 0 by grind]
    subst m
    have := Rat.mul_nonneg (show 0 ≤ A-L by grind) pY
    grind
  rw [show min A L = A by grind, show max 0 (L-A) = L-A by grind]
  have k : max 0 (m-t) ≤ mL := by grind
  have b := Rat.mul_le_mul_of_nonneg_left k (show 0 ≤ L-A by grind)
  subst m
  grind

/-- Exact elimination common to both accepted final tests. No division by κ. -/
theorem eliminate {M S m s e c D θ Q err : Rat}
    (balance : M = S+s+e-m)
    (credits : M-c ≤ (1-θ)*(S-Q))
    (cross : c ≤ θ*(M+D*(m-s-e))+err) :
    (1-θ+θ*D)*(s+e) + (1-θ)*Q - (1-θ+θ*D)*m ≤ err := by
  subst M
  grind

/-- Strict final obstruction (22), retaining the separation of the two prices.
    All the graph hypotheses enter through balance, ordinary credits, and
    the summed crossing estimates. -/
theorem finalObstruction {M S m s e c D θ A L mY mL t err : Rat}
    (balance : M = S+s+e-m) (parts : m = mY+mL)
    (pY : 0 ≤ mY) (pL : 0 ≤ mL) (cap : mY ≤ t)
    (credits : M-c ≤ (1-θ)*(S-(A*mY+L*mL)))
    (cross : c ≤ θ*(M+D*(m-s-e))+err)
    (hθ : 0 ≤ θ) (lt : θ < 1) (hd : 0 ≤ D) (pe : 0 < e) :
    (1-θ+θ*D)*s + ((1-θ)*min A L-(1-θ+θ*D))*m +
      (1-θ)*max 0 (L-A)*max 0 (m-t) < err := by
  have b := priceSplit (A:=A) (L:=L) parts pY pL cap
  have r := Rat.mul_le_mul_of_nonneg_left b (show 0 ≤ 1-θ by grind)
  have u := eliminate balance credits cross
  have h := Rat.mul_nonneg hθ hd
  have g := Rat.mul_pos (show 0 < 1-θ+θ*D by grind) pe
  grind

/-- A uniform lower bound on the full left side, on a single owner interval.
    The constants X and Y are lower bounds on the two numerical coefficients. -/
theorem slab {C C₀ C₁ κ s m s₀ m₀ A L t X Y : Rat}
    (ct : 0 ≤ C₀) (cl : C₀ ≤ C) (cu : C ≤ C₁)
    (hi : m₀ ≤ m) (lo : s₀ ≤ s) (pn : 0 ≤ m₀) (ps : 0 ≤ s)
    (xp : 0 ≤ X) (xv : X ≤ κ*min A L-C₁)
    (yp : 0 ≤ Y) (yv : Y ≤ κ*max 0 (L-A)) :
    C₀*s₀+X*m₀+Y*max 0 (m₀-t) ≤
      C*s+(κ*min A L-C)*m+κ*max 0 (L-A)*max 0 (m-t) := by
  have a₁ := Rat.mul_le_mul_of_nonneg_left lo ct
  have a₂ := Rat.mul_le_mul_of_nonneg_right cl ps
  have b₁ := Rat.mul_le_mul_of_nonneg_left hi xp
  have b₂ := Rat.mul_le_mul_of_nonneg_right (show X ≤ κ*min A L-C by grind)
    (show 0 ≤ m by grind)
  have f : max 0 (m₀-t) ≤ max 0 (m-t) := by grind
  have g₁ := Rat.mul_le_mul_of_nonneg_left f yp
  have g₂ := Rat.mul_le_mul_of_nonneg_right yv (show 0 ≤ max 0 (m-t) by grind)
  grind

end Private617.Rank
#print axioms Private617.Rank.principal
#print axioms Private617.Rank.aggregateCrossing
#print axioms Private617.Rank.priceSplit
#print axioms Private617.Rank.eliminate
#print axioms Private617.Rank.finalObstruction
#print axioms Private617.Rank.slab
