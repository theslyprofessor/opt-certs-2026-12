import RankRows
import RankCosts

/-! The crossing bound from ordered incidence and local contact counts.
    The score f(x) below is e times the number of neighbours x has in
    the receiving private clique. The ambient row L is the sender cell. -/
noncomputable section
open Classical FixGraph FixGraph.Front.Replacement
namespace Private617.Rank
set_option maxHeartbeats 3600000
variable {V : Type} [Space V]

private theorem halfGain (D : Charges V) (i j : V) (L : V → Prop)
    (symm : ∀ x y, D i j x y → D i j y x)
    (sub : ∀ x y, D i j x y → L x)
    {A a e : Rat} {f : V → Rat}
    (contacts : ∀ x y, D i j x y → A ≤ f x+f y) (pa : 0 ≤ a) (pe : 0 ≤ e) :
    A*a*mass D i j e ≤
      e*rows L (fun x => a*e*((n D i j x:Rat)*f x)) := by
  have h := incidentGain D i j L symm sub (f:=f) (g:=A/2) (fun x y h => by
    have := contacts x y h
    grind)
  have p := Rat.mul_nonneg pe (Rat.mul_nonneg pa pe)
  have z := Rat.mul_le_mul_of_nonneg_left h p
  rw [qMul]
  unfold mass
  grind

/-- (15) from a rational upper bound E for the actual edge mass.
    A=2(tᵢⱼ-dⱼ), B=1-dⱼ, M=oᵢ, X an upper miss, and
    M*B+X*A≤θ*A*B expresses the admissible slope without division. -/
theorem directCross {D P : Charges V} {i j : V} {L : V → Prop}
    {f : V → Rat} {e M X A B θ E : Rat}
    (sd : ∀ x y, D i j x y → D i j y x)
    (sp : ∀ x y, P i j x y → P i j y x)
    (ld : ∀ x y, D i j x y → L x)
    (lp : ∀ x y, P i j x y → L x)
    (pe : 0 ≤ e) (pm : 0 ≤ M) (px : 0 ≤ X) (pt : 0 < θ)
    (ap : 0 < A) (ab : A ≤ B) (rate : M*B+X*A ≤ θ*A*B)
    (bounds : ∀ x, L x →
      (e*(n D i j x:Rat) ≤ M ∧ e*(n P i j x:Rat) ≤ X) ∨
      ((n D i j x:Rat)=0 ∧ e*(n P i j x:Rat) ≤ M))
    (cd : ∀ x y, D i j x y → A ≤ f x+f y)
    (cp : ∀ x y, P i j x y → B ≤ f x+f y)
    (pf : ∀ x, L x → 0 ≤ f x) (space : e*rows L f ≤ E) :
    mass D i j e+mass P i j e ≤ θ*E := by
  let a := (θ*A)⁻¹
  let b := (θ*B)⁻¹
  have t₁ := Rat.mul_pos pt ap
  have t₂ := Rat.mul_pos pt (show 0 < B by grind)
  have p₁ : 0 ≤ a := Rat.le_of_lt (Rat.inv_pos.mpr t₁)
  have p₂ : 0 ≤ b := Rat.le_of_lt (Rat.inv_pos.mpr t₂)
  have dena : θ*A*a=1 := Rat.mul_inv_cancel _ (by grind)
  have denb : θ*B*b=1 := Rat.mul_inv_cancel _ (by grind)
  apply priceCross pm px ap ab pt rate dena denb
  intro double single
  have key (x : V) (hx : L x) :
      a*e*(n D i j x:Rat)+b*e*(n P i j x:Rat) ≤ 1 := by
    rcases bounds x hx with both|one
    · have u := Rat.mul_le_mul_of_nonneg_left both.1 p₁
      have v := Rat.mul_le_mul_of_nonneg_left both.2 p₂
      grind
    have v := Rat.mul_le_mul_of_nonneg_left one.2 p₂
    rw [one.1]
    grind
  have limit : rows L (fun x => a*e*((n D i j x:Rat)*f x)) +
      rows L (fun x => b*e*((n P i j x:Rat)*f x)) ≤ rows L f := by
    rw [←qAdd]
    apply qMono
    intro x hx
    have w := Rat.mul_le_mul_of_nonneg_right (key x hx) (pf x hx)
    grind
  have upper := Rat.mul_le_mul_of_nonneg_left limit pe
  have d := halfGain D i j L sd ld cd p₁ pe
  have p := halfGain P i j L sp lp cp p₂ pe
  grind

/-- Translation from the pair's missed-list score to contacts on the
    receiving private clique. R is r-1 and size = r - raw deficit. -/
theorem fromMissed {R size X Y a b : Int} {d t e : Rat}
    (x : a+X=size) (y : b+Y=size)
    (gain : 2*t ≤ e*((2*R-X-Y:Int):Rat)) (dd : e*((R-size:Int):Rat) ≤ d) :
    2*(t-d) ≤ e*(a:Rat)+e*(b:Rat) := by
  have z : a+b = (2*R-X-Y)-2*(R-size) := by omega
  have h := congrArg (fun v : Int => (v:Rat)) z
  simp only [Rat.intCast_add,Rat.intCast_sub,Rat.intCast_mul,Rat.intCast_ofNat] at h gain dd
  have w := congrArg (fun q : Rat => e*q) h
  grind

end Private617.Rank
#print axioms Private617.Rank.directCross
#print axioms Private617.Rank.fromMissed
