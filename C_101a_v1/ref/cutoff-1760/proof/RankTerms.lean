import RankWeights

/-! Conversion of the integer reserve, endpoint scores, threshold
    coefficients and private/double incidence bounds into Envelope. -/
noncomputable section
open Classical FixGraph FixGraph.Front.Replacement
namespace Private617.Rank
set_option maxHeartbeats 4200000
variable {V : Type} [Space V]

def coeff (e t o z β : Rat) : Rat := e*(t-o)/(β*(z-o))
def unitPrice (e β : Rat) : Rat := e*e/(2*β)

theorem unitPriceFacts {e β : Rat} (pb : 0 < β) :
    0 ≤ unitPrice e β ∧ 2*unitPrice e β*β = e*e := by
  have p : 0 < 2*β := by grind
  have q : unitPrice e β*(2*β) = e*e :=
    Rat.div_mul_cancel (show 2*β ≠ 0 by grind)
  have nn : 0 ≤ e*e := by
    by_cases v : 0 ≤ e
    · exact Rat.mul_nonneg v v
    have w : 0 ≤ -e := by grind
    have := Rat.mul_nonneg w w
    grind
  refine ⟨Rat.le_of_mul_le_mul_right (by grind) p,by grind⟩

theorem coeffFacts {e t o z β : Rat} (pe : 0 ≤ e) (po : 0 ≤ o) (lo : o < t)
    (hz : t ≤ z) (pb : 0 < β) :
    0 ≤ coeff e t o z β ∧
    coeff e t o z β*β*z ≤ e*t ∧
    e*coeff e t o z β ≤ 2*unitPrice e β ∧
    2*(t-o)*unitPrice e β ≤ coeff e t o z β*(e*(z-o)) := by
  let a := coeff e t o z β
  have p : 0 < z-o := by grind
  have g := Rat.mul_pos pb p
  have w : a*(β*(z-o)) = e*(t-o) := Rat.div_mul_cancel (show β*(z-o) ≠ 0 by grind)
  have h := Rat.mul_nonneg pe (show 0 ≤ t-o by grind)
  have nn : 0 ≤ a := Rat.le_of_mul_le_mul_right (by grind) g
  have x := Rat.mul_le_mul_of_nonneg_left (show t-o ≤ z-o by grind) pe
  have top : a*β ≤ e := Rat.le_of_mul_le_mul_right (by grind) p
  have q := (unitPriceFacts (e:=e) pb).2
  refine ⟨nn,?_,?_,?_⟩
  · have k := Rat.mul_le_mul_of_nonneg_right top po
    change a*β*z ≤ e*t
    grind
  · have k := Rat.mul_le_mul_of_nonneg_left top pe
    apply Rat.le_of_mul_le_mul_right _ pb
    change e*a*β ≤ _
    grind
  · apply Rat.le_of_mul_le_mul_right _ pb
    have left := congrArg (fun v => (t-o)*v) q
    have right := congrArg (fun v => e*v) w
    change _ ≤ a*(e*(z-o))*β
    grind

theorem pointLimit {e t o z T β M X d p : Rat}
    (pe : 0 ≤ e) (po : 0 ≤ o) (lo : o < t) (hz : t ≤ z) (ht : z ≤ T)
    (pb : 0 < β) (px : 0 ≤ X) (pd : 0 ≤ d) (pp : 0 ≤ p)
    (rate : t*(M*T+X*z) ≤ β*z*T)
    (bounds : (e*d ≤ M ∧ e*p ≤ X) ∨ (d=0 ∧ e*p ≤ M)) :
    coeff e t o z β*d + coeff e t o T β*p ≤ 1 := by
  have aa := coeffFacts pe po lo hz pb
  have bb := coeffFacts pe po lo (Rat.le_trans hz ht) pb
  have tp : 0 ≤ t := by grind
  have zp : 0 < z := by grind
  have zp' : 0 < T := by grind
  have bp := Rat.mul_pos pb zp
  have positive := Rat.mul_pos bp zp'
  have k := Rat.mul_nonneg tp px
  have k' := Rat.mul_nonneg k (Rat.le_of_lt zp)
  apply Rat.le_of_mul_le_mul_right _ positive
  rcases bounds with u|u
  · have d₁ := Rat.mul_le_mul_of_nonneg_right aa.2.1 pd
    have d₂ := Rat.mul_le_mul_of_nonneg_left u.1 tp
    have d₃ := Rat.mul_le_mul_of_nonneg_right
      (show coeff e t o z β*β*z*d ≤ t*M by grind) (Rat.le_of_lt zp')
    have p₁ := Rat.mul_le_mul_of_nonneg_right bb.2.1 pp
    have p₂ := Rat.mul_le_mul_of_nonneg_left u.2 tp
    have p₃ := Rat.mul_le_mul_of_nonneg_right
      (show coeff e t o T β*β*T*p ≤ t*X by grind) (Rat.le_of_lt zp)
    grind
  have p₁ := Rat.mul_le_mul_of_nonneg_right bb.2.1 pp
  have p₂ := Rat.mul_le_mul_of_nonneg_left u.2 tp
  have p₃ := Rat.mul_le_mul_of_nonneg_left ht (Rat.mul_nonneg bb.1 (Rat.le_of_lt pb))
  have p₄ := Rat.mul_le_mul_of_nonneg_right p₃ pp
  have p₅ := Rat.mul_le_mul_of_nonneg_right
    (show coeff e t o T β*β*z*p ≤ t*M by grind) (Rat.le_of_lt zp')
  rw [u.1]
  grind

def scaled (e : Rat) (f : V → Int) (x : V) : Rat := (e*e)*(f x:Rat)

theorem scaleQuota {L : V → Prop} {f : V → Int} {r : Int} {e : Rat}
    (raw : ∀ S : V → Prop, (∀ x, S x → L x) →
      2*onS S f ≤ r+size S*(size S-1))
    (pe : 0 ≤ e) (S : V → Prop) (sub : ∀ x, S x → L x) :
    2*rows S (scaled e f) ≤ 2*((r:Rat)*e*e/2)+(size S:Rat)*e*((size S:Rat)*e-e) := by
  have w := Rat.intCast_le_intCast.mpr (raw S sub)
  simp only [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_sub,Rat.intCast_ofNat] at w
  have g := Rat.mul_le_mul_of_nonneg_left w (Rat.mul_nonneg pe pe)
  unfold scaled
  rw [qMul,qCast]
  grind

theorem scaleGain {R m X Y : Int} {e t : Rat} (pe : 0 ≤ e)
    (raw : 2*t ≤ e*((2*R-X-Y:Int):Rat)) :
    2*(e*(t-e*(m:Rat))) ≤ (e*e)*((R-m-X:Int):Rat)+(e*e)*((R-m-Y:Int):Rat) := by
  simp only [Rat.intCast_sub,Rat.intCast_mul,Rat.intCast_ofNat] at raw ⊢
  have := Rat.mul_le_mul_of_nonneg_left raw pe
  grind

/-- The reserve is twice the original raw slack. After this step every
    charge has the weight e²/(2β) per orientation. -/
theorem fromIntegerReserve {D P : Charges V} {U L : V → Prop} {π : V → V} {j : V}
    (id : Incidence D U L π j) (ip : Incidence P U L π j)
    {e t T : Rat} {z β M X : V → Rat} {R m reserve : Int} {miss : V → Int}
    (raw : ∀ S : V → Prop, (∀ x, S x → L x) →
      2*onS S (fun x => R-m-miss x) ≤ reserve+size S*(size S-1))
    (pe : 0 ≤ e) (po : 0 ≤ e*(m:Rat)) (lo : e*(m:Rat) < t)
    (range : ∀ i, U i → t ≤ z i ∧ z i ≤ T)
    (pb : ∀ i, U i → 0 < β i) (px : ∀ i, U i → 0 ≤ X i)
    (rates : ∀ i, U i → t*(M i*T+X i*z i) ≤ β i*z i*T)
    (localBounds : ∀ i, U i → ∀ x, L x → π x=i →
      (e*(n D i j x:Rat) ≤ M i ∧ e*(n P i j x:Rat) ≤ X i) ∨
      ((n D i j x:Rat)=0 ∧ e*(n P i j x:Rat) ≤ M i))
    (gd : ∀ i, U i → ∀ x y, D i j x y → 2*z i ≤ e*((2*R-miss x-miss y:Int):Rat))
    (gp : ∀ i, U i → ∀ x y, P i j x y → 2*T ≤ e*((2*R-miss x-miss y:Int):Rat)) :
    Envelope (t-e*(m:Rat))
      (credited D U j (fun i => unitPrice e (β i)) +
       credited P U j (fun i => unitPrice e (β i))) ((reserve:Rat)*e*e/2) := by
  have d := fun i h => coeffFacts pe po lo (range i h).1 (pb i h)
  have p := fun i h => coeffFacts pe po lo (Rat.le_trans (range i h).1 (range i h).2) (pb i h)
  refine weightedEnvelope (a:=fun i => coeff e t (e*(m:Rat)) (z i) (β i))
    (b:=fun i => coeff e t (e*(m:Rat)) T (β i))
    (g:=fun i => e*(z i-e*(m:Rat))) (h:=fun _ => e*(T-e*(m:Rat)))
    id ip (scaleQuota raw pe) pe (fun i h => (d i h).1) (fun i h => (p i h).1)
    ?_ (fun i h => (d i h).2.2.1) (fun i h => (p i h).2.2.1)
    (fun i h => (d i h).2.2.2) (fun i h => (p i h).2.2.2) ?_ ?_
  · intro i u x hx h
    have pd : 0 ≤ (n D i j x:Rat) := by
      simpa only [Rat.intCast_ofNat] using Rat.intCast_le_intCast.mpr
        (show 0 ≤ n D i j x from sz _)
    have pp : 0 ≤ (n P i j x:Rat) := by
      simpa only [Rat.intCast_ofNat] using Rat.intCast_le_intCast.mpr
        (show 0 ≤ n P i j x from sz _)
    exact pointLimit pe po lo (range i u).1 (range i u).2 (pb i u) (px i u)
      pd pp (rates i u) (localBounds i u x hx h)
  · intro i u x y a
    exact scaleGain (m:=m) pe (gd i u x y a)
  · intro i u x y a
    exact scaleGain (m:=m) pe (gp i u x y a)

end Private617.Rank
#print axioms Private617.Rank.fromIntegerReserve
