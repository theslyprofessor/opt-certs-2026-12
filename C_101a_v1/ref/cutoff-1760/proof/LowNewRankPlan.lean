



/- Derived from RankPlan.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Adapted imports and estimates for the three-row argument in the 1,760 proof. -/
import LowNewRankBand
import LowNewRankFee

/-! A finite, graph-independent direct test for one recipient band.
    The sender list is reused for every actual light row. -/
noncomputable section
open Classical FixGraph FixGraph.Front FixGraph.Front.Replacement FixGraph.Front.Route
namespace Private617.Rank
set_option maxHeartbeats 5600000
set_option maxRecDepth 14000

structure Inbox where
  β : Rat
  v : Rat
  U : Table Rat

def laneOK (B : Box) (t : Thresholds) (L : Table Limits) (C : Inbox)
    (dst src : Band) : Prop :=
  let z := t.route src dst
  let T := B.single dst
  let U := C.U.get src
  let S := L.get src
  t.atDest dst ≤ z ∧ z ≤ T ∧ B.E ≤ U ∧
    S.q * B.upper dst+2*B.E*B.E ≤ (U-B.E)*(U-B.E) ∧
    t.atDest dst*(S.m*T+U*z) ≤ C.β*z*T

instance (B : Box) (t : Thresholds) (L : Table Limits) (C : Inbox) (dst src : Band) :
    Decidable (laneOK B t L C dst src) := by
  unfold laneOK;infer_instance

def inboxOK (B : Box) (t : Thresholds) (L : Table Limits) (C : Inbox) (dst : Band) : Prop :=
  let S := L.get dst
  0 < C.β ∧ 0 ≤ t.atDest dst ∧ 0 ≤ S.k ∧
    CapOK (t.atDest dst) (1-S.u) C.β S.q S.k S.m C.v ∧
    Others dst (laneOK B t L C dst)

instance (B : Box) (t : Thresholds) (L : Table Limits) (C : Inbox) (dst : Band) :
    Decidable (inboxOK B t L C dst) := by
  unfold inboxOK Others; infer_instance

def priceOK (B : Box) (t : Thresholds) (L : Table Limits) (A : Table PriceList)
    (dst src : Band) : Prop :=
  priceCheck (decide (src=.rest)) (L.get src) B.E (B.low dst) (B.upper dst)
    (t.route src dst) (A.get src) = true

def allowance (A : Table PriceList) (b : Band) (dst : Band) :=
  if dst=b then (0:Rat) else (A.get b).bound

def rebate (dst : Band) (t : Thresholds) (C : Inbox) (L : Table Limits) : Rat :=
  if dst=.rest then obstruct (t.atDest dst) C.β C.v / (1+L.rest.k) else 0

def directCheck (B : Box) (t : Thresholds) (L : Table Limits) (C : Inbox)
    (A : Table PriceList) (dst : Band) : Prop :=
  inboxOK B t L C dst ∧ (C.v < 0 ∨
    (Others dst (priceOK B t L A dst) ∧ 0 ≤ A.rest.bound ∧
     L.rest.m ≤ 2*(1-L.rest.u) ∧
     allowance A .first dst + allowance A .second dst + (1-B.a-B.x-rebate dst t C L)*A.rest.bound ≤
        obstruct (t.atDest dst) C.β C.v))

instance (B : Box) (t : Thresholds) (L : Table Limits) (C : Inbox)
    (A : Table PriceList) (dst : Band) :
    Decidable (directCheck B t L C A dst) := by
  unfold directCheck Others priceOK;infer_instance

variable {V : Type} [Space V] {D Y i j : V}
variable {G : Graph V} {P : V → Prop} {π : V → V} {r : Int} {e : Rat}
variable {B : Box} {t : Thresholds} {L : Table Limits} {C : Inbox} {A : Table PriceList}

def routed (D Y : V) (t : Thresholds) (e : Rat) :=
  rawThreshold (chooseThresholds t D Y) e

theorem Regions.envelope (g : Regions G P r π e D Y B t L) (pj : P j)
    (ok : inboxOK B t L C (band D Y j)) :
    ∃ U : Rat, 0 ≤ U ∧ Envelope (t.atDest (band D Y j)-owned G P π e j) U
      (reserve G r π e j) ∧ inboundMass G P r (routed D Y t e) π e j ≤ C.β*U := by
  have lane (i : V) (h : senders P j i) :=
    ok.2.2.2.2.accept g.fit.diff h.2
  have range : ∀ i, senders P j i → t.atDest (band D Y j) ≤ chooseThresholds t D Y i j ∧
      chooseThresholds t D Y i j ≤ B.single (band D Y j) := by
    intro i h
    rw [thresholdBand t g.fit.diff]
    exact ⟨(lane i h).1,(lane i h).2.1⟩
  refine costEnvelope g.frame g.cliqueCap g.pos g.gate g.choose pj range
    (g.single pj) ok.1 ?_
  intro i h X guard
  rw [thresholdBand t g.fit.diff]
  obtain ⟨tl,th,low,upper,rate⟩ := lane i h
  have nj := (g.limits pj).2
  have p := g.holds i h.1
  have u := guard.coarse (Rat.le_of_lt g.pos) g.small p.nonneg
    (deficitPos g.frame (Rat.le_of_lt g.pos) pj) p.small nj low upper
  have nt := ok.2.1
  have nz := Rat.le_trans nt tl
  have m := Rat.mul_le_mul_of_nonneg_right p.absolute (Rat.le_trans nz th)
  have n := Rat.mul_le_mul_of_nonneg_right u nz
  apply Rat.le_trans _ rate
  apply Rat.mul_le_mul_of_nonneg_left _ nt
  grind

theorem Regions.charge (g : Regions G P r π e D Y B t L) (pj : P j)
    (rates : Others (band D Y j) (priceOK B t L A (band D Y j)))
    (pi : P i) (ij : i≠j) :
    toll G P r (routed D Y t e) π e i j ≤
      if decide (band D Y i=.rest) then deficit G P r e i*(A.get (band D Y i)).bound
      else (A.get (band D Y i)).bound :=
  directPrice g.frame g.cliqueCap g.pos g.unit g.gate g.choose pi pj ij
    (g.holds i pi) g.small (g.limits pj).1 (g.limits pj).2 (thresholdBand t g.fit.diff i j)
    (rates.accept g.fit.diff ij)

theorem Regions.incoming (g : Regions G P r π e D Y B t L) (pj : P j)
    (rates : Others (band D Y j) (priceOK B t L A (band D Y j))) (p : 0 ≤ A.rest.bound)
    (cut : Rat) (valid : cut ≤ 0 ∨
      (senders (senders P D) Y j ∧ cut ≤ deficit G P r e j)) :
    inboundMass G P r (routed D Y t e) π e j ≤
    allowance A .first (band D Y j)+allowance A .second (band D Y j)+
      (1-B.a-B.x-cut)*A.rest.bound := by
  let c := fun i => toll G P r (routed D Y t e) π e i j
  have self : c j = 0 := tollSelf g.frame g.cliqueCap g.gate g.choose e j
  have d : c D ≤ allowance A .first (band D Y j) := by
    unfold allowance
    split
    next h => rw [←firstBand.mp h,self];exact Rat.le_refl
    next h =>
      have a := g.charge pj rates g.fit.fst (fun u => h (firstBand.mpr u.symm))
      rw [bandD] at a
      exact a
  have y : c Y ≤ allowance A .second (band D Y j) := by
    unfold allowance
    split
    next h => rw [←(secondBand g.fit.diff).mp h,self];exact Rat.le_refl
    next h =>
      have a := g.charge pj rates g.fit.snd (fun u => h ((secondBand g.fit.diff).mpr u.symm))
      rw [bandY g.fit.diff] at a
      exact a
  let O := senders (senders P D) Y
  have part (Z : V → Prop) (sub : ∀ i, Z i → O i) :
      rows Z c ≤ rows Z (fun i => deficit G P r e i*A.rest.bound) := by
    apply qMono
    intro i hi
    have h := sub i hi
    by_cases eq : i=j
    · subst i
      rw [self]
      exact Rat.mul_nonneg (deficitPos g.frame (Rat.le_of_lt g.pos) pj) p
    have a := g.charge pj rates h.1.1 eq
    rw [bandRest h] at a
    exact a
  have rest : rows O c ≤ (1-B.a-B.x-cut)*A.rest.bound := by
    have mass : rows O (deficit G P r e) ≤ 1-B.a-B.x := g.lightBudget
    rcases valid with h|⟨hj,h⟩
    · have b := part O (fun _ a => a)
      rw [qRight] at b
      exact Rat.le_trans b (Rat.mul_le_mul_of_nonneg_right (by grind) p)
    have b := part (senders O j) (fun _ a => a.1)
    rw [qRight] at b
    rw [rowsFocus hj] at mass
    rw [rowsFocus hj, self, Rat.zero_add]
    exact Rat.le_trans b (Rat.mul_le_mul_of_nonneg_right (by grind) p)
  unfold O at rest
  have a := rowsFocus pj c
  rw [self,Rat.zero_add] at a
  change rows (senders P j) c ≤ _
  have qY : senders P D Y := ⟨g.fit.snd,Ne.symm g.fit.diff⟩
  rw [←a,rowsFocus g.fit.fst,rowsFocus qY]
  grind

/-- The reserve at a failed recipient forces a lower bound on that
recipient's own deficit, which is excluded from its list of senders. -/
private theorem reserveCost {S : Limits} {d o m w a : Rat}
    (h : Holds S d o m) (eq : w=m+d-o) (pk : 0 ≤ S.k)
    (hu : S.m ≤ 2*(1-S.u)) (low : a ≤ w) : a / (1+S.k) ≤ d := by
  have ho := h.absolute
  have hx := Rat.mul_nonneg h.positive (show 0 ≤ 2*(1-S.u)-o by grind)
  have raw := h.raw
  have pos : 0 < 1+S.k := by grind
  apply Rat.le_of_mul_le_mul_right _ pos
  rw [Rat.div_mul_cancel (show 1+S.k ≠ 0 by grind)]
  grind

theorem Regions.direct (g : Regions G P r π e D Y B t L) (pj : P j)
    (ok : directCheck B t L C A (band D Y j)) :
    inboundMass G P r (routed D Y t e) π e j ≤ reserve G r π e j := by
  obtain ⟨_,pu,env,cost⟩ := g.envelope pj ok.1
  have s := g.holds j pj
  have hs := reservePos g.frame π (Rat.le_of_lt g.pos) j
  have eq := reserveEq g.choose g.unit j
  apply Classical.byContradiction
  intro no
  have fail := Rat.not_le.mp no
  have cap := capAtFailure s.absolute (s.owner ok.1.2.2.1 eq) pu env fail cost ok.1.2.2.2.1
  rcases ok.2 with neg|⟨rates,p,hu,test⟩
  · have := s.positive
    grind
  have lb := failureAtCap pu env fail cost hs cap
  dsimp only at lb
  have low : obstruct (t.atDest (band D Y j)) C.β C.v ≤ reserve G r π e j := by
    unfold obstruct loss
    grind
  apply no
  refine Rat.le_trans (g.incoming pj rates p (rebate (band D Y j) t C L) ?_)
    (Rat.le_trans test low)
  unfold rebate
  split
  next tag =>
    have pk := ok.1.2.2.1
    rw [tag,Table.get] at s pk
    right
    refine ⟨⟨⟨pj,?_⟩,?_⟩,reserveCost s eq pk hu low⟩
    · intro h
      rw [firstBand.mpr h] at tag
      contradiction
    · intro h
      rw [(secondBand g.fit.diff).mpr h] at tag
      contradiction
  next => exact Or.inl Rat.le_refl

end Private617.Rank
#print axioms Private617.Rank.Regions.envelope
#print axioms Private617.Rank.Regions.direct
