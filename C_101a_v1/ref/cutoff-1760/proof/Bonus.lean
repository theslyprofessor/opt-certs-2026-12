import RatRows

/-! Nonlinear arrival rebate by one rational supporting line.
    The same bonus works simultaneously for every later prescription.
    The local output need only upper-bound the excess. -/
noncomputable section
open Classical FixGraph.Front.Replacement
namespace FixGraph.Front.Extension
set_option maxHeartbeats 4000000

def rebated (n b x y : Rat) : Prop :=
  x ≤ y ∧ 2*(y+b)*x ≤ (2*(y+b)-n)*y

private theorem squareNN (x : Rat) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  have a : 0 ≤ -x := by grind
  have := Rat.mul_nonneg a a
  grind

/-- If the mean is X, the available mean y is u.
    D,s,t encode the tangent to y - ny/(2(y+b)) at u. -/
private theorem tangentParams {h n b X : Rat} (ph : 0 ≤ h) (qn : h ≤ n)
    (pb : 0 < b) (px : 0 < X) (quota : h*X ≤ (n-h)*(b-h/2)) :
    ∃ D s t : Rat, 0 < D ∧ 0 < s ∧ D*X+t ≤ s*(X+(n-h)/2) ∧
      ∀ x y, 0 ≤ x → s*y=D*x+t → rebated n b x y := by
  let u := X+(n-h)/2
  have pu : 0 < u := by unfold u; grind
  have en : 0 ≤ n := by grind
  have up : 0 < u+b := by grind
  have cap : n*u ≤ (n-h)*(u+b) := by unfold u; grind
  have limit : n ≤ 2*(u+b) := by
    have w := Rat.mul_le_mul_of_nonneg_right
      (show n-h ≤ 2*u by unfold u; grind) (Rat.le_of_lt up)
    exact Rat.le_of_mul_le_mul_right (by grind) pu
  let D := 2*(u+b)*(u+b)
  let s := D-n*b
  let t := n*u*u
  have pd : 0 < D := Rat.mul_pos (by grind) up
  have ps : 0 < s := by
    have a := Rat.mul_nonneg (show 0 ≤ 2*(u+b)-n by grind) (Rat.le_of_lt pb)
    have c := Rat.mul_pos pu up
    unfold s D
    grind
  have mean : D*X+t ≤ s*u := by
    have a := Rat.mul_le_mul_of_nonneg_right cap (Rat.le_of_lt up)
    have j := congrArg (fun z => D*z) (show u=X+(n-h)/2 from rfl)
    unfold s t D at *
    grind
  refine ⟨D,s,t,pd,ps,mean,?_⟩
  intro x y px' e
  have lift : x ≤ y := by
    have e₁ := Rat.mul_nonneg (Rat.mul_nonneg en (Rat.le_of_lt pb)) px'
    have e₂ := Rat.mul_nonneg en (squareNN u)
    apply Rat.le_of_mul_le_mul_left _ ps
    unfold s t at *
    grind
  have rem := Rat.mul_nonneg (Rat.mul_nonneg en (Rat.le_of_lt pb)) (squareNN (y-u))
  have q := congrArg (fun z => 2*(y+b)*z) e
  refine ⟨lift,Rat.le_of_mul_le_mul_left ?_ pd⟩
  unfold s t D at *
  grind

variable {V : Type} [Space V]
variable {A : V → Prop} {x : V → Rat} {ρ n b : Rat}

theorem creditLeSum (nn : ∀ v, A v → 0 ≤ x v) {v : V} (pv : A v) :
    x v ≤ rows A x := by
  have s : ∀ w, w=v → A w := by rintro w rfl; exact pv
  have h : rows A (fun w => (I (w=v):Rat)*x v) ≤ rows A x := by
    apply qMono
    intro w pw
    by_cases e : w=v
    · subst w
      rw [pos (show v=v from rfl),Rat.intCast_ofNat,Rat.one_mul]
      exact Rat.le_refl
    rw [neg e,Rat.intCast_ofNat,Rat.zero_mul]
    exact nn w pw
  rw [←qRestrict (S:=fun w => w=v) s (fun _ => x v),qConst,
    show size (fun w => w=v) = 1 from sing v,Rat.intCast_ofNat,Rat.one_mul] at h
  exact h

/-- h is the arrival mass |A|ρ. Empty rows, a full quota h=n and
    zero individual excess all require no division by zero. -/
theorem rationalBonus (pρ : 0 ≤ ρ) (pb : 0 < b)
    (px : ∀ v, A v → 0 ≤ x v)
    (qn : (size A:Rat)*ρ ≤ n)
    (quota : ρ*rows A x ≤ (n-(size A:Rat)*ρ)*(b-(size A:Rat)*ρ/2)) :
    ∃ y : V → Rat, (∀ v, A v → rebated n b (x v) (y v)) ∧
      rows A y ≤ rows A x + (size A:Rat)*((n-(size A:Rat)*ρ)/2) := by
  have pa := Rat.intCast_nonneg.mpr (sz A)
  by_cases ex : ∃ v, A v ∧ 0 < x v
  · obtain ⟨v,pv,gt⟩ := ex
    have la : 1 ≤ size A := by
      rw [←sing v]
      apply sizeMono (P:=fun w => w=v)
      rintro w rfl
      exact pv
    have pa' : 0 < (size A:Rat) := by
      have a := Rat.intCast_le_intCast.mpr la
      rw [Rat.intCast_ofNat] at a
      grind
    let X := rows A x/(size A:Rat)
    have ex : X*(size A:Rat)=rows A x := Rat.div_mul_cancel (by grind)
    have xp : 0 < X := by
      have a := creditLeSum px pv
      apply (Rat.mul_lt_mul_right pa').mp
      grind
    have full : ((size A:Rat)*ρ)*X ≤ (n-(size A:Rat)*ρ)*(b-(size A:Rat)*ρ/2) := by
      rw [show (size A:Rat)*ρ*X=ρ*rows A x by rw [←ex]; grind]
      exact quota
    obtain ⟨D,s,t,_,ps,mean,guard⟩ := tangentParams (Rat.mul_nonneg pa pρ) qn pb xp full
    let y := fun v => (D*x v+t)/s
    have same (w : V) : s*y w=D*x w+t := by
      rw [Rat.mul_comm]
      exact Rat.div_mul_cancel (by grind)
    refine ⟨y,fun w pw => guard _ _ (px w pw) (same w),?_⟩
    have sumEq : rows A (fun w => s*y w) = rows A (fun w => D*x w+t) :=
      qEq fun w _ => same w
    rw [qMul,qAdd,qMul,qConst] at sumEq
    have lim := Rat.mul_le_mul_of_nonneg_right mean pa
    apply Rat.le_of_mul_le_mul_left _ ps
    rw [←ex] at sumEq ⊢
    grind
  have z := Rat.mul_nonneg pa (show 0 ≤ (n-(size A:Rat)*ρ)/2 by grind)
  refine ⟨x,?_,by grind⟩
  intro v pv
  have a := px v pv
  have u : ¬ 0 < x v := fun t => ex ⟨v,pv,t⟩
  rw [show x v=0 by grind]
  unfold rebated
  grind

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.rationalBonus
