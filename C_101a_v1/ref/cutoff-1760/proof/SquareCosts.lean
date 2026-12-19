import RatRows

noncomputable section
open Classical
namespace FixGraph.Front.Inversion
open FixGraph.Front.Replacement
set_option maxHeartbeats 3600000

variable {V : Type} [Space V]

private theorem squareNonneg (a : Rat) : 0 ≤ a*a := by
  by_cases p : 0 ≤ a
  · exact Rat.mul_nonneg p p
  · have q : 0 ≤ -a := by grind
    have := Rat.mul_nonneg q q
    grind

theorem rowCauchy (S : V → Prop) (f : V → Rat) (n : 0 < (size S:Rat)) :
    rows S f * rows S f ≤ (size S:Rat) * rows S (fun i => f i * f i) := by
  let q := (size S:Rat)
  let v := rows S f
  have h : 0 ≤ rows S (fun i => q*q*(f i*f i) - 2*q*v*f i + v*v) := by
    apply qNonneg
    intro i _
    have := squareNonneg (q*f i-v)
    grind
  rw [qAdd,qSub,qMul,qMul,qConst] at h
  change 0 ≤ q*q*rows S (fun i => f i*f i) - 2*q*v*v + q*(v*v) at h
  change v*v ≤ q * rows S (fun i => f i*f i)
  apply Classical.byContradiction
  intro bad
  have := (Rat.mul_lt_mul_right (c:=q) n).mpr
    (show q * rows S (fun i => f i*f i) < v*v by grind)
  grind

private theorem sqBound {x a r y z : Rat} (px : 0 ≤ x) (pa : 0 ≤ a)
    (short : z ≤ y) (p : Prop) :
    let e := (I p : Rat)
    let u := (a+a*e)-2*x*(r-y)
    u*u + 4*x*a*(r+e*(r-z)) - (a*a + 3*a*a*e) ≤
      4*x*(x*((r-y)*(r-y)) + a*(2*y-z)) := by
  intro e u
  have credit := Rat.mul_le_mul_of_nonneg_left short (Rat.mul_nonneg px pa)
  rcases ind p with k|k
  · have h : e=0 := by simp only [e,k,Rat.intCast_ofNat]
    unfold u
    rw [h]
    grind
  · have h : e=1 := by simp only [e,k,Rat.intCast_ofNat]
    unfold u
    rw [h]
    grind

private theorem squareCorrection {v G a k q x w : Rat} (n : 0 ≤ x) (bound : w ≤ G)
    (s : v = q*a + a*k - 2*x*w) :
    let p := max 0 (a*(q+k)-2*x*G)
    p*p ≤ v*v := by
  let t := a*(q+k)-2*x*G
  change (if 0≤t then t else 0)*(if 0≤t then t else 0) ≤ v*v
  by_cases p : 0 ≤ t
  · rw [if_pos p]
    have le := Rat.mul_le_mul_of_nonneg_left bound n
    have u : t ≤ v := by unfold t; grind
    have l := Rat.mul_le_mul_of_nonneg_left u p
    have h := Rat.mul_le_mul_of_nonneg_right u (Rat.le_trans p u)
    grind
  · rw [if_neg p,Rat.zero_mul]
    exact squareNonneg _

/-- Retain the missed lengths on any chosen subfamily K. The correction
uses only an upper bound on the sum of signed deficits. No denominator
other than the unit of the supplied data is implicit. -/
theorem keepLists {S K : V → Prop} (subK : ∀ i, K i → S i) (y z : V → Rat)
    (widthOK : ∀ i, S i → z i ≤ y i)
    {a r G Q : Rat} (pa : 0 ≤ a) (m : 2 ≤ (size S:Rat))
    (budget : rows S (fun i => r-y i) ≤ G)
    (squares : rows S (fun i => (r-y i)*(r-y i)) ≤ Q) :
    let q := (size S:Rat)
    let k := (size K:Rat)
    let x := q-1
    let p := max 0 (a*(q+k)-2*x*G)
    p*p + q*(4*x*a*((q+k-2)*r-rows K z)-(q+3*k)*a*a) ≤
      q*4*x*(x*Q + a*(2*rows S y-2*r-rows S z)) := by
  intro q k x p
  let e := fun i => (I (K i):Rat)
  let w := fun i => (a+a*e i)-2*x*(r-y i)
  have pq : 0 < q := by unfold q;grind
  have px : 0 ≤ x := by unfold x q;grind
  have count : rows S e = k := by
    unfold e k
    rw [qCast]
    change (onS S (fun i => I (K i)):Rat) = (size K:Rat)
    rw [onI]
    have eqn : size (fun i => S i ∧ K i) = size K :=
      szEq fun i => ⟨And.right,fun t => ⟨subK i t,t⟩⟩
    rw [eqn]
  have total : rows S w = q*a + a*k - 2*x*rows S (fun i => r-y i) := by
    unfold w
    rw [qSub,qAdd,qConst,qMul,count,qMul]
  have correction : p*p ≤ q*rows S (fun i => w i*w i) :=
    Rat.le_trans (squareCorrection px budget total) (rowCauchy S w pq)
  have raw : rows S (fun i => w i*w i + 4*x*a*(r+e i*(r-z i)) - (a*a+3*a*a*e i)) ≤
      rows S (fun i => 4*x*(x*((r-y i)*(r-y i))+a*(2*y i-z i))) := by
    apply qMono
    intro i si
    exact sqBound px pa (widthOK i si) (K i)
  have cnt := qRestrict subK (fun i => r-z i)
  rw [qSub,qConst] at cnt
  change (size K:Rat)*r-rows K z = rows S (fun i => e i*(r-z i)) at cnt
  rw [qSub,qAdd,qMul,qAdd S (fun _ => r),qConst,←cnt,qAdd,qConst,qMul,count,
      qMul,qAdd,qMul,qMul,qSub,qMul] at raw
  have bs := Rat.mul_le_mul_of_nonneg_left squares px
  have us := Rat.mul_le_mul_of_nonneg_left bs (show 0 ≤ 4*x by grind)
  have inc := Rat.mul_le_mul_of_nonneg_left us (Rat.le_of_lt pq)
  have term := Rat.mul_le_mul_of_nonneg_left raw (Rat.le_of_lt pq)
  unfold q k at *
  grind

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.keepLists
