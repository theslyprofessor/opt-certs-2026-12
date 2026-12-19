/- Derived from RankDiscount.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Adapted imports and estimates for the three-row argument in the 1,760 proof. -/
import LowNewRankBase
import LowNewRankPlan
import LowNewRankSplit

/-! The two ordinary prices. All conditions on non-first senders
    stay fixed when moving between owner slabs. -/
noncomputable section
open Classical FixGraph FixGraph.Front FixGraph.Front.Replacement FixGraph.Front.Route
namespace Private617.Rank
set_option maxHeartbeats 5400000
set_option maxRecDepth 14000

structure Discount where
  p : Rat
  u : Rat
  h : Rat
  r₀ : Rat
  r₁ : Rat

def creditLane (B : Box) (t : Thresholds) (L : Table Limits) (C : Discount)
    (κ : Rat) (dst src : Band) : Prop :=
  let T := t.atDest dst
  let z := t.route src dst
  T ≤ z ∧ z ≤ B.single dst ∧
  (src=.first ∨
    (B.E ≤ C.h ∧ B.upper src*B.upper dst+2*B.E*B.E ≤ (C.h-B.E)*(C.h-B.E) ∧
      (L.get src).m+C.h ≤ κ*C.p))

def discountOK (B : Box) (t : Thresholds) (L : Table Limits)
    (C : Discount) (κ : Rat) (dst : Band) : Prop :=
  let T := t.atDest dst
  let J := B.upper dst
  let M := (L.get dst).m
  0 < C.p ∧ B.E ≤ C.u ∧ B.b*J+2*B.E*B.E ≤ (C.u-B.E)*(C.u-B.E) ∧
  C.p ≤ T+C.r₀ ∧ C.p ≤ T-M+C.r₁ ∧
  C.r₀*C.r₀ ≤ T*T-2*J ∧ C.r₁*C.r₁ ≤ T*T-2*J+2*(1-C.u-T)*M ∧
  2*J < T*T ∧ T ≤ 1-C.u ∧ M < T ∧
  Others dst (creditLane B t L C κ dst)

instance (B : Box) (t : Thresholds) (L : Table Limits)
    (C : Discount) (κ : Rat) (dst : Band) :
    Decidable (discountOK B t L C κ dst) := by
  unfold discountOK Others creditLane;infer_instance

def offer (t : Thresholds) (C : Discount) (v q : Rat) (dst : Band) : Prop :=
  0 < q ∧ q*t.atDest dst*(v+C.u) ≤ C.p*t.route .first dst

instance (t : Thresholds) (C : Discount) (v q : Rat) (dst : Band) :
    Decidable (offer t C v q dst) := by
  unfold offer;infer_instance

variable {V : Type} [Space V] {D Y i j : V}
variable {G : Graph V} {P : V → Prop} {π : V → V} {r : Int} {e : Rat}
variable {B : Box} {t : Thresholds} {L : Table Limits} {C : Discount}

theorem Regions.discounted (g : Regions G P r π e D Y B t L) (pj : P j)
    (yb : B.y ≤ B.b) (hb : B.h ≤ B.b)
    {κ q v : Rat} (pk : 0 < κ) (ov : owned G P π e D ≤ v)
    (ok : discountOK B t L C κ (band D Y j))
    (bid : offer t C v q (band D Y j)) :
    κ*q*toll G P r (routed D Y t e) π e D j+
      ordinaryIn G P r (routed D Y t e) π e D j ≤ κ*reserve G r π e j := by
  obtain ⟨pp,lo,up,p₀,p₁,h₀,h₁,test,guard,sm,lanes⟩ := ok
  have step (i : V) (h : senders P j i) := lanes.accept g.fit.diff h.2
  have range : ∀ i, senders P j i →
      t.atDest (band D Y j) ≤ chooseThresholds t D Y i j ∧
      chooseThresholds t D Y i j ≤ B.single (band D Y j) := by
    intro i h
    rw [thresholdBand t g.fit.diff]
    exact ⟨(step i h).1,(step i h).2.1⟩
  have hj := (g.limits pj).2
  have raw := g.pricedOwner yb hb pj hj lo up
  have o := (g.holds j pj).absolute
  have pe := Rat.le_of_lt g.pos
  have pt := Rat.le_trans (ownedPos G P π pe j) (Rat.le_trans o (Rat.le_of_lt sm))
  refine payOrdinary g.frame g.cliqueCap g.pos g.gate g.choose pj g.fit.fst
    range (g.single pj) pp pk bid.1 ?_ p₀ p₁ h₀ h₁ test guard o sm ?_
  · intro i pi X hx
    rw [thresholdBand t g.fit.diff]
    have pd := deficitPos g.frame pe pi.1
    have py := deficitPos g.frame pe pj
    by_cases a : i=D
    · subst i
      rw [if_pos rfl,bandD]
      have u := hx.coarse pe g.small pd py g.fit.peak.2 hj lo up
      have h := Rat.mul_le_mul_of_nonneg_left (show owned G P π e D+X ≤ v+C.u by grind)
        (Rat.mul_nonneg (Rat.le_of_lt bid.1) pt)
      have a := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans h bid.2) (Rat.le_of_lt pk)
      grind
    rw [if_neg a,Rat.one_mul]
    have b := (step i pi).2.2.resolve_left (fun h => a (firstBand.mp h))
    have u := hx.coarse pe g.small pd py (g.limits pi.1).2 hj b.1 b.2.1
    have z := Rat.mul_le_mul_of_nonneg_left (step i pi).1 (Rat.le_of_lt (Rat.mul_pos pk pp))
    have m := (g.holds i pi.1).absolute
    have y := b.2.2
    have h := Rat.mul_le_mul_of_nonneg_left
      (show owned G P π e i+X ≤ κ*C.p by grind) pt
    grind
  rw [reserveEq g.choose g.unit]
  grind

def pricesOK (t : Thresholds) (Y H : Discount) (p : Piece Prices) : Prop :=
  offer t Y p.hi p.data.A .second ∧ offer t H p.hi p.data.L .rest

instance (t : Thresholds) (Y H : Discount) (p : Piece Prices) :
    Decidable (pricesOK t Y H p) := by
  unfold pricesOK;infer_instance

theorem Regions.paymentAt (g : Regions G P r π e D Y B t L)
    (yb : B.y ≤ B.b) (hb : B.h ≤ B.b)
    {θ : Rat} {S H : Discount} {p : Piece Prices}
    (lt : θ < 1) (o : owned G P π e D ≤ p.hi)
    (first : discountOK B t L S (1-θ) .second)
    (light : discountOK B t L H (1-θ) .rest)
    (bids : pricesOK t S H p) :
    PaidAt G P r (routed D Y t e) π e D Y θ p := by
  intro j h
  have pk : 0 < 1-θ := by grind
  by_cases a : j=Y
  · subst j
    rw [if_pos rfl]
    exact g.discounted (C:=S) g.fit.snd yb hb pk o
      (by rw [bandY g.fit.diff];exact first)
      (by rw [bandY g.fit.diff];exact bids.1)
  rw [if_neg a]
  have tag := bandRest (Y:=Y) (i:=j) (P:=P) (D:=D) ⟨h,a⟩
  exact g.discounted (C:=H) h.1 yb hb pk o
    (by rw [tag];exact light) (by rw [tag];exact bids.2)

end Private617.Rank
#print axioms Private617.Rank.Regions.discounted
#print axioms Private617.Rank.Regions.paymentAt
