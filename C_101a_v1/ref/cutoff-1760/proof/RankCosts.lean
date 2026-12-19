import Init

/-! Rational inequalities for direct crossing costs, errors on tiny rows,
    and simultaneous threshold choices. -/
namespace Private617.Rank
set_option maxHeartbeats 2800000

private theorem sqNN (x : Rat) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  have n : 0 ≤ -x := by grind
  have := Rat.mul_nonneg n n
  grind

private theorem affineUpper {l r x a b u : Rat}
    (lo : l ≤ x) (hi : x ≤ r) (hl : a*l+b ≤ u) (hr : a*r+b ≤ u) :
    a*x+b ≤ u := by
  by_cases h : 0 ≤ a
  · have := Rat.mul_le_mul_of_nonneg_left hi h
    grind
  have := Rat.mul_le_mul_of_nonneg_left lo (show 0 ≤ -a by grind)
  grind

/-- Heavy against light. δ is the common light margin. -/
theorem markedThreshold {v δ ε J d h y : Rat}
    (py : 0 ≤ y) (hy : y ≤ h) (m : d ≤ J)
    (l : ε ≤ v*δ) (r : J*h+ε ≤ v*(h+δ)) :
    d*y+ε ≤ v*(y+δ) := by
  have c := affineUpper (a:=J-v) (b:=ε) (u:=v*δ) py hy (by grind) (by grind)
  have := Rat.mul_le_mul_of_nonneg_right m py
  grind

/-- Two heavy destinations. Only the four corners are needed because
    the quadratic terms involving both coordinates cancel. -/
theorem dualThreshold {a b x y D Y δ γ ε : Rat}
    (al : a ≤ D) (bu : D ≤ b) (xl : x ≤ Y) (yu : Y ≤ y)
    (ax : ε ≤ γ*a+δ*(x+γ)) (ay : ε ≤ γ*a+δ*(y+γ))
    (bx : ε ≤ γ*b+δ*(x+γ)) (by' : ε ≤ γ*b+δ*(y+γ)) :
    D*Y+ε ≤ (D+δ)*(Y+γ) := by
  have m := affineUpper (a:= -γ) (b:=ε) (u:=δ*(x+γ)) al bu (by grind) (by grind)
  have n := affineUpper (a:= -γ) (b:=ε) (u:=δ*(y+γ)) al bu (by grind) (by grind)
  have := affineUpper (a:= -δ) (b:=ε-γ*D) (u:=δ*γ) xl yu (by grind) (by grind)
  grind

/-- Crossing bound after multiplying the endpoint probabilities by
    the common slope θ. Coefficients are expressed by product equalities. -/
theorem priceCross {o X a b θ A B cD cP E : Rat}
    (po : 0 ≤ o) (px : 0 ≤ X) (pa : 0 < A) (ab : A ≤ B) (pt : 0 < θ)
    (rate : o*B+X*A ≤ θ*A*B)
    (dena : θ*A*a = 1) (denb : θ*B*b = 1)
    (cross : a*o+b*X ≤ 1 → b*o ≤ 1 → A*a*cD+B*b*cP ≤ E) :
    cD+cP ≤ θ*E := by
  have pb : 0 < B := by grind
  have ta := Rat.mul_pos pt pa
  have tb := Rat.mul_pos pt pb
  have qa : 0 ≤ a := Rat.le_of_mul_le_mul_left (by grind) ta
  have qb : 0 ≤ b := Rat.le_of_mul_le_mul_left (by grind) tb
  have ab' : b ≤ a := by
    apply Rat.le_of_mul_le_mul_left _ ta
    have := Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_left ab
      (Rat.le_of_lt pt)) qb
    grind
  have c : a*o+b*X ≤ 1 := by
    apply Rat.le_of_mul_le_mul_left _ (Rat.mul_pos ta pb)
    have h₁ : θ*A*B*(a*o) = o*B := by
      rw [show θ*A*B*(a*o) = θ*A*a*(o*B) by grind, dena, Rat.one_mul]
    have h₂ : θ*A*B*(b*X) = X*A := by
      rw [show θ*A*B*(b*X) = θ*B*b*(X*A) by grind, denb, Rat.one_mul]
    rw [Rat.mul_add,h₁,h₂,Rat.mul_one]
    exact rate
  have d : b*o ≤ 1 := by
    have := Rat.mul_le_mul_of_nonneg_right ab' po
    have := Rat.mul_nonneg qb px
    grind
  have g := Rat.mul_le_mul_of_nonneg_left (cross c d) (Rat.le_of_lt pt)
  rw [show θ*(A*a*cD+B*b*cP)=θ*A*a*cD+θ*B*b*cP by grind,dena,denb] at g
  grind

/-- The integer lower bound on a positive normalized deficit is used
    exactly here. At d=0 the sender has no charge at all. -/
theorem shiftedMissError {e d X J R : Rat}
    (pe : 0 < e) (pd : e ≤ d) (pj : 0 ≤ J) (pr : 0 ≤ R)
    (shift : (X-e)*(X-e) ≤ (d-e)*J+e*e)
    (upper : e*J ≤ R*R) :
    2*e*X ≤ d*(4*e+R) := by
  have ep := Rat.le_of_lt pe
  have dn : 0 ≤ d := by grind
  by_cases h : X ≤ 2*e
  · have := Rat.mul_le_mul_of_nonneg_left (show X ≤ 2*d by grind) ep
    have := Rat.mul_nonneg dn pr
    grind
  have hp : 0 < X-2*e := by grind
  have dif : (X-2*e)*(X-2*e) ≤ (d-e)*J := by
    have := Rat.mul_pos pe hp
    grind
  have b := Rat.mul_le_mul_of_nonneg_left dif
    (Rat.mul_nonneg (show 0 ≤ 4*e by grind) ep)
  have f := Rat.mul_nonneg (sqNN (d-2*e)) (Rat.mul_nonneg ep pj)
  have g := Rat.mul_le_mul_of_nonneg_left upper (sqNN d)
  have w : 2*e*(X-2*e) ≤ d*R := by
    apply Classical.byContradiction
    intro bad
    have pos := Rat.mul_nonneg dn pr
    have err := Rat.mul_pos (show 0 < 2*e*(X-2*e)-d*R by grind)
      (show 0 < 2*e*(X-2*e)+d*R by grind)
    grind
  have := Rat.mul_le_mul_of_nonneg_left pd ep
  grind

/-- Linear interpolation of the sender's principal part, valid even
    when the coefficient of its receiving deficit is negative. -/
theorem principalCost {d o m u K ρ q lo hi v j J y W : Rat}
    (pd : 0 ≤ d) (po : 0 ≤ o) (dy : o = d*ρ)
    (dq : d ≤ q) (rh : 0 ≤ hi)
    (hl : lo ≤ ρ) (hr : ρ ≤ hi) (jl : j ≤ y) (jr : y ≤ J)
    (mass : 2*m ≤ 2*u*o + o*o + 2*K*d)
    (cap : 2*u+q*hi ≤ 2*v)
    (a : K+v*lo+j*(1-lo) ≤ W) (b : K+v*lo+J*(1-lo) ≤ W)
    (c : K+v*hi+j*(1-hi) ≤ W) (f : K+v*hi+J*(1-hi) ≤ W) :
    m+y*(d-o) ≤ d*W := by
  have left := affineUpper (a:=1-lo) (b:=K+v*lo) (u:=W) jl jr (by grind) (by grind)
  have right := affineUpper (a:=1-hi) (b:=K+v*hi) (u:=W) jl jr (by grind) (by grind)
  have full := affineUpper (a:=v-y) (b:=K+y) (u:=W) hl hr (by grind) (by grind)
  have bound := Rat.mul_le_mul_of_nonneg_left full pd
  have up₁ := Rat.mul_le_mul_of_nonneg_left hr pd
  have up₂ := Rat.mul_le_mul_of_nonneg_right dq rh
  have up₃ := Rat.mul_le_mul_of_nonneg_right (show 2*u+o ≤ 2*v by grind) po
  subst o
  grind

/-- The special second-row penalty in (21). -/
theorem secondPrincipal {a b D Y y o m u q : Rat}
    (da : a ≤ D) (db : D ≤ b) (dy : Y ≤ y) (py : 0 ≤ Y)
    (pb : 0 ≤ b) (po : 0 ≤ o) (oq : o ≤ q) (cap : m ≤ u*o) :
    m+D*(Y-o) ≤ b*y + q*max 0 (u-a) := by
  have upper := Rat.mul_le_mul_of_nonneg_right db py
  have upper' := Rat.mul_le_mul_of_nonneg_left dy pb
  have paid := Rat.mul_le_mul_of_nonneg_right (show u-D ≤ max 0 (u-a) by grind) po
  have paid' := Rat.mul_le_mul_of_nonneg_right oq (show 0 ≤ max 0 (u-a) by grind)
  grind

end Private617.Rank
#print axioms Private617.Rank.markedThreshold
#print axioms Private617.Rank.dualThreshold
#print axioms Private617.Rank.priceCross
#print axioms Private617.Rank.shiftedMissError
#print axioms Private617.Rank.principalCost
#print axioms Private617.Rank.secondPrincipal
