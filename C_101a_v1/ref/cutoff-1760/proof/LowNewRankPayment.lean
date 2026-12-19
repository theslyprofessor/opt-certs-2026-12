/- Derived from RankPayment.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Adapted imports and estimates for the three-row argument in the 1,760 proof. -/
import LowNewRankUse

/-! Dispatch with a target price in each direction. The auxiliary
    coefficient β can be eliminated by taking β = budget / price. -/
noncomputable section
open Classical FixGraph FixGraph.Front FixGraph.Front.Replacement FixGraph.Front.Route
namespace Private617.Rank
set_option maxHeartbeats 5200000
set_option maxRecDepth 14000
variable {V : Type} [Space V]
variable {G : Graph V} {P : V → Prop} {π : V → V} {τ z : V → V → Rat}
variable {r : Int} {j i L : V} {e : Rat}

theorem rowsFocus {P : V → Prop} (pi : P i) (f : V → Rat) :
    rows P f = f i + rows (senders P i) f := by
  rw [←rowsOne i f, qRestrict (S:=fun x => x=i) (L:=P)
    (fun x h => by rw [h];exact pi),qRestrict (S:=senders P i) (L:=P)
    (fun _ h => h.1),←qAdd]
  apply qEq
  intro x px
  by_cases h : x=i
  · have a : ¬senders P i x := fun u => u.2 h
    rw [pos h,neg a]
    simp only [Rat.intCast_ofNat,Rat.one_mul,Rat.zero_mul,Rat.add_zero]
  rw [neg h,pos (show senders P i x from ⟨px,h⟩)]
  simp only [Rat.intCast_ofNat,Rat.one_mul,Rat.zero_mul,Rat.zero_add]

def inboundMass (G : Graph V) (P : V → Prop) (r : Int) (τ : V → V → Rat)
    (π : V → V) (e : Rat) (j : V) :=
  rows (senders P j) (fun i => toll G P r τ π e i j)

theorem priceEnvelope (F : Frame G P r) (K : cap G (allV V) r)
    (pe : 0 < e) (gate : Gates G P r (rawThreshold z e)) (w : cheapest G P π)
    (pj : P j) {t T C : Rat} {price : V → Rat}
    (range : ∀ i, senders P j i → t ≤ z i j ∧ z i j ≤ T)
    (hi : 2*T ≤ e*(top G P r j:Rat))
    (pc : 0 < C) (pp : ∀ i, senders P j i → 0 < price i)
    (rate : ∀ i, senders P j i → ∀ X,
        MissGuard e (deficit G P r e i) (deficit G P r e j) X →
        price i*(t*(owned G P π e i*T+X*z i j)) ≤ C*z i j*T) :
    ∃ U : Rat, 0 ≤ U ∧ Envelope (t-owned G P π e j) U (reserve G r π e j) ∧
      rows (senders P j) (fun i => price i*toll G P r (rawThreshold z e) π e i j) ≤ C*U := by
  let β := fun i => C/price i
  have paid (i : V) (h : senders P j i) : β i*price i=C :=
    Rat.div_mul_cancel (show price i ≠ 0 by have := pp i h; grind)
  have pb (i : V) (h : senders P j i) : 0 < β i := by
    apply Rat.lt_of_mul_lt_mul_right _ (Rat.le_of_lt (pp i h))
    rw [Rat.zero_mul,paid i h]
    exact pc
  have den : ∀ i, senders P j i → price i*β i ≤ C := by
    intro i h
    rw [Rat.mul_comm,paid i h]
    exact Rat.le_refl
  refine ⟨invoice G P r (rawThreshold z e) π e j β,
    receiptsNonneg _ _ _ _ _ pb,actualEnvelope F K pe gate w pj range hi pb ?_,
    valueAll _ _ _ pb den⟩
  intro i h X hx
  apply Rat.le_of_mul_le_mul_left _ (pp i h)
  have b := rate i h X hx
  rw [←paid i h] at b
  grind

theorem costEnvelope (F : Frame G P r) (K : cap G (allV V) r)
    (pe : 0 < e) (gate : Gates G P r (rawThreshold z e)) (w : cheapest G P π)
    (pj : P j) {t T B : Rat}
    (range : ∀ i, senders P j i → t ≤ z i j ∧ z i j ≤ T)
    (hi : 2*T ≤ e*(top G P r j:Rat)) (pb : 0 < B)
    (rate : ∀ i, senders P j i → ∀ X,
        MissGuard e (deficit G P r e i) (deficit G P r e j) X →
        t*(owned G P π e i*T+X*z i j) ≤ B*z i j*T) :
    ∃ U : Rat, 0 ≤ U ∧ Envelope (t-owned G P π e j) U (reserve G r π e j) ∧
      inboundMass G P r (rawThreshold z e) π e j ≤ B*U := by
  have h := priceEnvelope (price:=fun _ => 1) F K pe gate w pj range hi pb
    (fun _ _ => by grind)
    (fun i a X b => by rw [Rat.one_mul];exact rate i a X b)
  simpa only [Rat.one_mul,inboundMass] using h

theorem priceRate {o X t t' T C p : Rat}
    (pt : 0 ≤ t) (pp : 0 ≤ p) (px : 0 ≤ X)
    (lo : t ≤ t') (hi : t' ≤ T) (test : p*t*(o+X) ≤ C*t') :
    p*(t*(o*T+X*t')) ≤ C*t'*T := by
  have h := Rat.mul_le_mul_of_nonneg_right test
    (Rat.le_trans pt (Rat.le_trans lo hi))
  have a := Rat.mul_le_mul_of_nonneg_left hi (Rat.mul_nonneg (Rat.mul_nonneg pp pt) px)
  grind

theorem unitBlend {o m : Rat} (po : 0 ≤ o) (hi : o ≤ m) :
    ∃ w : Rat, 0 ≤ w ∧ w ≤ 1 ∧ o = w*m := by
  by_cases h : m=0
  · exact ⟨0,by grind,by grind,by grind⟩
  have p : 0 < m := by grind
  have a : o/m*m = o := Rat.div_mul_cancel h
  exact ⟨o/m,Rat.le_of_mul_le_mul_right (by grind) p,
    Rat.le_of_mul_le_mul_right (by grind) p,a.symm⟩

def ordinaryIn (G : Graph V) (P : V → Prop) (r : Int) (τ : V → V → Rat)
    (π : V → V) (e : Rat) (L j : V) :=
  rows (senders P L) (fun i => toll G P r τ π e i j)

theorem priceToll (F : Frame G P r) (K : cap G (allV V) r)
    (gate : Gates G P r τ) (w : cheapest G P π) (e : Rat)
    (pj : P j) (pL : P L) (a : Rat) :
    rows (senders P j) (fun i => (if i=L then a else 1)*toll G P r τ π e i j) =
      a*toll G P r τ π e L j + ordinaryIn G P r τ π e L j := by
  let f := fun i => (if i=L then a else 1)*toll G P r τ π e i j
  have row := rowsFocus pj f
  have zz : f j = 0 := by
    unfold f
    rw [tollSelf F K gate w,Rat.mul_zero]
  rw [zz,Rat.zero_add] at row
  change rows (senders P j) f = _
  rw [←row,rowsFocus pL f]
  have u : rows (senders P L) f = ordinaryIn G P r τ π e L j := by
    apply qEq
    intro i h
    unfold f
    rw [if_neg h.2,Rat.one_mul]
  rw [u]
  unfold f
  rw [if_pos rfl]

/-- The ordinary row comparison (17)--(19). A can be either price.
    The test is in products only, with no positivity assumption on
    a sender's deficit or the existence of an incident pair. -/
theorem payOrdinary (F : Frame G P r) (K : cap G (allV V) r)
    (pe : 0 < e) (gate : Gates G P r (rawThreshold z e)) (w : cheapest G P π)
    (pj : P j) (pL : P L) {t T p κ A J m B r₀ r₁ : Rat}
    (range : ∀ i, senders P j i → t ≤ z i j ∧ z i j ≤ T)
    (hi : 2*T ≤ e*(top G P r j:Rat)) (pp : 0 < p) (pk : 0 < κ) (pa : 0 < A)
    (rate : ∀ i, senders P j i → ∀ X,
        MissGuard e (deficit G P r e i) (deficit G P r e j) X →
        (if i=L then κ*A else 1)*t*(owned G P π e i+X) ≤ κ*p*z i j)
    (p₀ : p ≤ t+r₀) (p₁ : p ≤ t-m+r₁)
    (h₀ : r₀*r₀ ≤ t*t-2*J) (h₁ : r₁*r₁ ≤ t*t-2*J+2*(B-t)*m)
    (test : 2*J < t*t) (guard : t ≤ B)
    (up : owned G P π e j ≤ m) (sm : m < t)
    (charge : 2*reserve G r π e j ≤
      2*J-2*B*owned G P π e j+owned G P π e j*owned G P π e j) :
    κ*A*toll G P r (rawThreshold z e) π e L j+
      ordinaryIn G P r (rawThreshold z e) π e L j ≤ κ*reserve G r π e j := by
  have po := ownedPos G P π (Rat.le_of_lt pe) j
  have pr : ∀ i, senders P j i → 0 < (if i=L then κ*A else 1) := by
    intro i _
    split
    · exact Rat.mul_pos pk pa
    · grind
  obtain ⟨U,pu,env,cost⟩ := priceEnvelope F K pe gate w pj range hi
    (Rat.mul_pos pk pp) pr (fun i h X x => priceRate (by grind)
      (Rat.le_of_lt (pr i h)) x.1 (range i h).1 (range i h).2 (rate i h X x))
  rw [priceToll F K gate w e pj pL] at cost
  obtain ⟨v,pv,lv,id⟩ := unitBlend po up
  have q := ordinaryPrice pv lv id p₀ p₁ h₀ h₁ test guard po
    (by grind) charge pu env
  have g := Rat.mul_le_mul_of_nonneg_left q (Rat.le_of_lt pk)
  grind

end Private617.Rank
#print axioms Private617.Rank.costEnvelope
#print axioms Private617.Rank.payOrdinary
