import RankOwners
import RatRows
noncomputable section
open Classical FixGraph FixGraph.Front.Replacement
namespace FixGraph.Front.Route
open Private617.Rank
set_option maxHeartbeats 4100000
variable {V : Type} [Space V]

/-- Eliminate the maximizing owner. Both linear estimates sum with the
    same coefficients, so even an empty support group needs no exception. -/
theorem slopeSum {Z : V → Prop} {f g : V → Rat} {a b v : Rat}
    (hb : 0 ≤ b) (hv : 0 ≤ v)
    (q : rows Z g ≤ a+v)
    (u : ∀ i, Z i → f i ≤ g i) (w : ∀ i, Z i → a*f i ≤ b*g i) :
    rows Z f ≤ b+v := by
  by_cases ab : a ≤ b
  · have z := qMono u
    grind
  have z := qMono w
  rw [qMul,qMul] at z
  have r := Rat.mul_le_mul_of_nonneg_left q hb
  have h := Rat.mul_le_mul_of_nonneg_right (show b ≤ a by grind) hv
  apply Rat.le_of_mul_le_mul_left _ (show 0 < a by grind)
  grind

theorem slopeBill {Z : V → Prop} {X Y : V → Rat} {p c K ε u e v : Rat}
    (pu : 0 ≤ u) (pe : 0 ≤ e) (pv : 0 ≤ v) (pk : 0 ≤ p*K)
    (cap : c ≤ p+ε) (top : p+ε ≤ u*(1-u))
    (balance : rows Z (fun i => e*(1-X i-Y i)) ≤ p+ε-c+v)
    (hot : ∀ i, Z i → u < X i ∧ X i ≤ Y i ∧ 3*X i ≤ 1 ∧ X i*Y i ≤ c ∧
      (X i-u)*(p+ε-X i*X i) ≤ p*K*(1-2*X i)) :
    rows Z (fun i => e*(X i-u)) ≤ p*K+v := by
  refine slopeSum pk pv balance ?_ ?_
  · intro i z
    obtain ⟨l,_,s,h,_⟩ := hot i z
    exact Rat.mul_le_mul_of_nonneg_left
      (highPoint pu l s (Rat.le_trans h (Rat.le_trans cap top))).2 pe
  · intro i z
    obtain ⟨l,d,s,h,r⟩ := hot i z
    have pos := (highPoint pu l s (Rat.le_trans h (Rat.le_trans cap top))).1
    have eq : (X i-u)/(1-X i-Y i)*(1-X i-Y i) = X i-u := Rat.div_mul_cancel (by grind)
    have bound := (rateOwner pu l d s h cap top eq r).2.2
    have b := Rat.mul_le_mul_of_nonneg_right bound (Rat.le_of_lt pos)
    rw [Rat.mul_assoc,Rat.mul_comm _ (1-X i-Y i),← Rat.mul_assoc,eq] at b
    have t := Rat.mul_le_mul_of_nonneg_left b pe
    grind

end FixGraph.Front.Route
set_option pp.fullNames true in
#print axioms FixGraph.Front.Route.slopeBill
