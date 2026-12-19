import RankTerms
import RankBridge

/-! Ordinary payments, including the separation between the large
    sender and the remaining ordinary senders. -/
noncomputable section
open Classical FixGraph FixGraph.Front.Replacement
namespace Private617.Rank
set_option maxHeartbeats 3200000
variable {V : Type} [Space V]

def sent (D P : Charges V) (i j : V) (e : Rat) :=
  mass D i j e + mass P i j e

def receipts (D P : Charges V) (U : V → Prop) (j : V) (e : Rat) (β : V → Rat) :=
  credited D U j (fun i => unitPrice e (β i)) +
    credited P U j (fun i => unitPrice e (β i))

theorem receiptsNonneg (D P : Charges V) (U : V → Prop) (j : V) (e : Rat)
    {β : V → Rat} (pos : ∀ i, U i → 0 < β i) :
    0 ≤ receipts D P U j e β := by
  have u : ∀ i, U i → 0 ≤ unitPrice e (β i) :=
    fun i hi => (unitPriceFacts (pos i hi)).1
  have := creditNonneg D j u
  have := creditNonneg P j u
  unfold receipts
  grind

private theorem valueSingle {U : V → Prop} (A : Charges V) (j : V)
    {price β : V → Rat} {e C : Rat}
    (pos : ∀ i, U i → 0 < β i)
    (cap : ∀ i, U i → price i*β i ≤ C) :
    rows U (fun i => price i * mass A i j e) ≤
      C * credited A U j (fun i => unitPrice e (β i)) := by
  unfold credited
  rw [←qMul]
  apply qMono
  intro i hi
  have q := unitPriceFacts (e:=e) (pos i hi)
  have nn : 0 ≤ (N A i j:Rat) := by
    have u : 0 ≤ N A i j := FixGraph.nonneg (fun _ => sz _)
    simpa only [Rat.intCast_ofNat] using Rat.intCast_le_intCast.mpr u
  have h := Rat.mul_le_mul_of_nonneg_right (cap i hi) (Rat.mul_nonneg q.1 nn)
  have eq : mass A i j e = β i*(unitPrice e (β i)*(N A i j:Rat)) := by
    have u := congrArg (fun x => x*(N A i j:Rat)) q.2
    unfold mass
    grind
  rw [eq]
  grind

/-- Price the entire receipt vector with arbitrary sender prices.
    Used with price=1 for failure and prices κA or 1 for ordinary rows. -/
theorem valueAll {U : V → Prop} (D P : Charges V) (j : V)
    {price β : V → Rat} {e C : Rat}
    (pos : ∀ i, U i → 0 < β i)
    (cap : ∀ i, U i → price i*β i ≤ C) :
    rows U (fun i => price i * sent D P i j e) ≤ C*receipts D P U j e β := by
  have d := valueSingle (e:=e) D j pos cap
  have p := valueSingle (e:=e) P j pos cap
  simp only [sent,receipts,Rat.mul_add,qAdd]
  grind

theorem receiverUpper {U : V → Prop} (D P : Charges V) (j : V)
    {β : V → Rat} {e B : Rat}
    (pos : ∀ i, U i → 0 < β i)
    (cap : ∀ i, U i → β i ≤ B) :
    rows U (fun i => sent D P i j e) ≤ B*receipts D P U j e β := by
  have h := valueAll (e:=e) (price:=fun _ => 1) (C:=B) D P j pos (fun i hi => by
    rw [Rat.one_mul]
    exact cap i hi)
  simpa only [Rat.one_mul] using h

theorem receivePayment {U : V → Prop} (D P : Charges V) (j : V)
    {β price : V → Rat} {e t J B m o w r₀ r₁ p κ s : Rat}
    (pos : ∀ i, U i → 0 < β i)
    (cap : ∀ i, U i → price i*β i ≤ κ*p)
    (pk : 0 ≤ κ)
    (lo : 0 ≤ w) (hi : w ≤ 1) (mix : o = w*m)
    (p₀ : p ≤ t+r₀) (p₁ : p ≤ t-m+r₁)
    (h₀ : r₀*r₀ ≤ t*t-2*J) (h₁ : r₁*r₁ ≤ t*t-2*J+2*(B-t)*m)
    (test : 2*J < t*t) (guard : t ≤ B) (po : 0 ≤ o) (sm : o < t)
    (charge : 2*s ≤ 2*J-2*B*o+o*o)
    (env : Envelope (t-o) (receipts D P U j e β) s) :
    rows U (fun i => price i * sent D P i j e) ≤ κ*s := by
  have q := ordinaryPrice lo hi mix p₀ p₁ h₀ h₁ test guard po sm charge
    (receiptsNonneg D P U j e pos) env
  have paid := Rat.mul_le_mul_of_nonneg_left q pk
  have h := valueAll (e:=e) D P j pos cap
  grind

/-- Any two price comparisons add, regardless of how many light rows
    are present. The rows indexed by Q are the ordinary rows. -/
theorem aggregateOrdinary (Q : V → Prop) {Y : V} (qy : Q Y)
    {fromOne other slack : V → Rat} {A L κ M c mY mL : Rat}
    (atY : fromOne Y = mY)
    (lights : rows (fun j => Q j ∧ j ≠ Y) fromOne = mL)
    (outbound : rows Q other = M-c)
    (payment : ∀ j, Q j →
      (if j=Y then κ*A else κ*L)*fromOne j+other j ≤ κ*slack j) :
    M-c ≤ κ*(rows Q slack-(A*mY+L*mL)) := by
  let B := fun j => Q j ∧ j ≠ Y
  have a : rows Q (fun j => (I (j=Y):Rat)*fromOne j) = mY :=
    (qRestrict (S:=fun j => j=Y) (L:=Q)
      (fun j h => by rw [h];exact qy) fromOne).symm.trans ((rowsOne Y _).trans atY)
  have b : rows Q (fun j => (I (B j):Rat)*fromOne j) = mL :=
    (qRestrict (S:=B) (L:=Q) (fun _ h => h.1) fromOne).symm.trans lights
  have k : rows Q (fun j =>
      κ*A*((I (j=Y):Rat)*fromOne j)+κ*L*((I (B j):Rat)*fromOne j)+other j) ≤
      rows Q (fun j => κ*slack j) := by
    apply qMono
    intro j q
    have p := payment j q
    by_cases h : j=Y
    · have u : ¬B j := fun w => w.2 h
      rw [pos h,neg u]
      rw [if_pos h] at p
      simp only [Rat.intCast_ofNat]
      grind
    have u : B j := ⟨q,h⟩
    rw [neg h,pos u]
    rw [if_neg h] at p
    simp only [Rat.intCast_ofNat]
    grind
  rw [qAdd,qAdd,qMul,qMul,qMul,a,b,outbound] at k
  grind

end Private617.Rank
#print axioms Private617.Rank.receiverUpper
#print axioms Private617.Rank.receivePayment
#print axioms Private617.Rank.aggregateOrdinary
