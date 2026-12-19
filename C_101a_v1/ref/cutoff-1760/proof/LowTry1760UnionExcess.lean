/- Derived from UnionExcess.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760NormPrice
import LowTry1760Denominator
noncomputable section
open Classical Private617
namespace FixGraph.Front.Replacement
set_option maxHeartbeats 4200000
set_option maxRecDepth 60000

variable {V : Type} [Space V]
variable {G : Graph V} {P L W : V → Prop}

theorem invAt1760 {r : Nat} (hr : 1760 ≤ r) :
    (r:Rat)⁻¹ ≤ 1/(1760:Rat) := by
  have rp : 0 < (r:Rat) := Rat.natCast_pos.mpr (by omega)
  have h0 : (1760:Rat) ≤ (r:Rat) := by
    simpa only [Rat.natCast_ofNat] using Rat.natCast_le_natCast.mpr hr
  have ep : 0 < (1760:Rat) := by grind
  have n : 0 ≤ 1/(1760:Rat) := by
    rw [Rat.div_def,Rat.one_mul]
    exact Rat.le_of_lt (Rat.inv_pos.mpr ep)
  apply canR rp
  have b := Rat.mul_le_mul_of_nonneg_left h0 n
  rw [Rat.div_mul_cancel (show (1760:Rat)≠0 by grind)] at b
  rw [Rat.mul_comm (r:Rat)⁻¹,Rat.mul_inv_cancel _ (by grind)]
  exact b

theorem weightedExcess {r prev i : Nat} {u B : Rat} {v : Row}
    (hr : 1760 ≤ r)
    (frame : Frame G P (r:Int)) (bound : cap G (allV V) (r:Int))
    (tangent : Tangents G (r:Int))
    (st : Stop G P (r:Int) 1760 prev B v i u L)
    (test : residualTest G r v i u)
    (heavy : HasHeavy G P L W) (pa : 0 ≤ v.a)
    (narrow : ∀ i, L i → (bDef G P (r:Int) i:Rat)*(r:Rat)⁻¹ ≤ v.a)
    (w : V → Rat) (low : ∀ i, L i → 0 ≤ w i)
    (capW : ∀ i, L i → v.mult*w i ≤ 1)
    (pay : ∀ i x, L i → W x → G.adj x i →
      (size (through G P W i x):Rat)/(r:Rat) ≤
      (size (misses G (sole G P i) x):Rat)/(r:Rat) * w i) :
    let k := ((v.n+i:Nat):Int)
    let d := ((size W-k*(r:Int):Int):Rat)*(r:Rat)⁻¹
    rows L w ≤ (load v (1/1760) 0 v.p0).c*(1+d-u) → d < v.x := by
  intro k d sumw
  let ρ := (r:Rat)⁻¹
  have rp : 0 < (r:Rat) := Rat.natCast_pos.mpr (by omega)
  have pρ := Rat.le_of_lt (Rat.inv_pos.mpr rp)
  have unit : ((r:Int):Rat)*ρ=1 := by
    rw [Rat.intCast_natCast]
    exact Rat.mul_inv_cancel _ (by grind)
  obtain ⟨N,m,nn,nm,lo,paid⟩ := payRational w low rp pay
  let price := totalPrice G P L W w*ρ*ρ
  have funds := priceNormalized nm G P L W ρ
  have f := rowEndpoints v st.row st.checked
  have large : 1 ≤ v.mult := by have := f.1; grind
  have n := f.2.2.2.2.1
  have small : 2 ≤ k := by unfold k; omega
  have enough : k + size L ≤ (r:Int) := by unfold k; have := st.count; omega
  have count : v.mult * rows L w ≤ v.mult * (load v (1/1760) 0 v.p0).c * (1+d-u) := by
    rw [Rat.mul_assoc v.mult (load v (1/1760) 0 v.p0).c]
    exact Rat.mul_le_mul_of_nonneg_left sumw (by grind)
  have charge := unionEstimate frame tangent heavy st.sub small enough unit pρ
    (invAt1760 hr) pa narrow large low capW count
  exact heavyExcess (price:=price) hr frame bound st test heavy nn lo paid funds charge

end FixGraph.Front.Replacement
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.weightedExcess
