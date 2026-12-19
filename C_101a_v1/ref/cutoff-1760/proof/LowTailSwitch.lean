import LowNewChain

/- An early test that forces a fourth large deficit permits a sharper estimate
on the three largest deficits in the same ranking. -/
open Private617
namespace Balanced

theorem third_large {r : Nat} {b : Nat → Int} (hr : 0 < r)
    (desc : ∀ i j, i ≤ j → b j ≤ b i)
    (h : (36 : Rat)/1000 < rawRow r b 3) :
    36 * ((r:Int) - 1) < 1000 * b 2 := by
  have p : 0 < (r:Rat) := Rat.natCast_pos.mpr hr
  unfold rawRow at h
  rw [Rat.lt_div_iff p] at h
  have q : ((36 * (r:Int) : Int) : Rat) < ((1000 * b 3 : Int) : Rat) := by
    simp only [Rat.intCast_mul, Rat.intCast_ofNat, Rat.intCast_natCast]
    grind
  have h3 := Rat.intCast_lt_intCast.mp q
  have := desc 2 3 (by decide)
  omega

theorem high_tail {r : Nat} {b : Nat → Int} (hr : 0 < r)
    (total : rawSum b r < (r:Int))
    (seed : 436*((r:Int)-1) < 1000*rawSum b 3) :
    rawTail r b 3 < 564/1000 := by
  have rp : 0 < (r : Rat) := Rat.natCast_pos.mpr hr
  have raw : (rawSum b r - rawSum b 3) * 1000 < 564 * (r : Int) := by omega
  unfold rawTail
  rw [Rat.div_lt_iff rp]
  apply (Rat.mul_lt_mul_right (c := 1000) (by decide)).mp
  rw [Rat.mul_assoc, Rat.mul_comm (r : Rat) 1000, ← Rat.mul_assoc,
      Rat.div_mul_cancel (by decide : (1000 : Rat) ≠ 0)]
  simpa only [Rat.intCast_mul, Rat.intCast_ofNat, Rat.intCast_natCast]
    using Rat.intCast_lt_intCast.mpr raw

end Balanced
set_option pp.fullNames true
#print axioms Balanced.third_large
#print axioms Balanced.high_tail

