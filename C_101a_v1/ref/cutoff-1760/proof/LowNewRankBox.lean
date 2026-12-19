/- Derived from RankBox.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Adapted imports and estimates for the three-row argument in the 1,760 proof. -/
import LowNewRankReturn

/-! A single finite certificate for the three classes. The only
    owner input to boxImpossible is the raw missing-pair bound.
    Both activation and the choice of the overdrawn recipient are
    recovered from the graph, independent of the certificate. -/
noncomputable section
open Classical FixGraph FixGraph.Front FixGraph.Front.Replacement FixGraph.Front.Route
namespace Private617.Rank
set_option maxHeartbeats 5200000
set_option maxRecDepth 14000

structure ExitCost where
  inp : Inbox
  R : ReturnCost
  S : Discount
  H : Discount
  slabs : List (Piece Prices)

def finale (B : Box) (t : Thresholds) (L : Table Limits) (F : ExitCost) : Prop :=
  0 ≤ B.a ∧ B.y ≤ B.b ∧ B.h ≤ B.b ∧ L.first.q=B.b ∧
  inboxOK B t L F.inp .first ∧
  discountOK B t L F.S (1-F.R.θ) .second ∧
  discountOK B t L F.H (1-F.R.θ) .rest ∧
  returnOK B t L F.S F.R ∧
  splitTest B.a B.b B.y t.toD F.inp.β F.R.θ (F.R.amount B) F.inp.v F.slabs=true ∧
  F.slabs.all (fun p => decide (pricesOK t F.S F.H p))=true

instance (B : Box) (t : Thresholds) (L : Table Limits) (F : ExitCost) :
    Decidable (finale B t L F) := by
  unfold finale;infer_instance

inductive Terminal where
  | direct (C : Inbox) (A : Table PriceList)
  | split (F : ExitCost)

def terminalOK (B : Box) (t : Thresholds) (L : Table Limits) : Terminal → Prop
  | .direct C A => directCheck B t L C A .first
  | .split F => finale B t L F

instance (B : Box) (t : Thresholds) (L : Table Limits) (X : Terminal) :
    Decidable (terminalOK B t L X) := by
  cases X <;> unfold terminalOK <;> infer_instance

structure Plan where
  t : Thresholds
  L : Table Limits
  first : Terminal
  second : Inbox
  secondFees : Table PriceList
  rest : Inbox
  restFees : Table PriceList

def planOK (B : Box) (p : Plan) : Prop :=
  gateCheck B p.t ∧
  limitsCheck p.L.first B.E ∧ p.L.first.q=B.b ∧
  limitsCheck p.L.second B.E ∧ p.L.second.q=B.y ∧
  limitsCheck p.L.rest B.E ∧ p.L.rest.q=B.h ∧
  terminalOK B p.t p.L p.first ∧
  directCheck B p.t p.L p.second p.secondFees .second ∧
  directCheck B p.t p.L p.rest p.restFees .rest

instance (B : Box) (p : Plan) : Decidable (planOK B p) := by
  unfold planOK;infer_instance

variable {V : Type} [Space V] {D Y i j : V}
variable {G : Graph V} {P : V → Prop} {π : V → V} {r : Int} {e : Rat}
variable {B : Box} {t : Thresholds} {L : Table Limits}

theorem Regions.splitAtFirst (g : Regions G P r π e D Y B t L)
    (numV : num V=r*r+1) {F : ExitCost} (ok : finale B t L F) :
    inboundMass G P r (routed D Y t e) π e D ≤ reserve G r π e D := by
  obtain ⟨pa,yb,hb,q,inp,c₂,c₃,ret,test,bids⟩ := ok
  have f := g.fit
  obtain ⟨_,pu,env,cost⟩ := g.envelope (C:=F.inp) f.fst (by rw [bandD];exact inp)
  rw [bandD,Thresholds.atDest] at env
  have h := g.holds D f.fst
  rw [bandD,Table.get] at h
  have owner := h.owner inp.2.2.1 (reserveEq g.choose g.unit D)
  have bound : CapOK t.toD (1-L.first.u) F.inp.β L.first.q L.first.k L.first.m F.inp.v :=
    inp.2.2.2.1
  rw [q] at owner bound
  obtain ⟨sY,cross⟩ := g.repay numV yb hb c₂ ret
  have py : senders P D Y := ⟨f.snd,Ne.symm f.diff⟩
  refine actualSplit g.frame g.cliqueCap numV g.pos g.unit g.gate g.choose f.fst py
    pa f.peak.1 f.peak.2 sY h.absolute owner pu env cost bound cross ret.1 ret.2.1 test ?_
  intro p hp _ upper
  simp only [List.all_eq_true,decide_eq_true_eq] at bids
  exact g.paymentAt yb hb ret.2.1 upper c₂ c₃ (bids p hp)

theorem Regions.closeFirst (g : Regions G P r π e D Y B t L)
    (numV : num V=r*r+1) {X : Terminal} (ok : terminalOK B t L X) :
    inboundMass G P r (routed D Y t e) π e D ≤ reserve G r π e D := by
  cases X with
  | direct C A =>
    exact g.direct (C:=C) (A:=A) g.fit.fst (by rw [bandD];exact ok)
  | split F => exact g.splitAtFirst (F:=F) numV ok

theorem Regions.reject {p : Plan} (g : Regions G P r π e D Y B p.t p.L)
    (hr : 999 ≤ r) (numV : num V=r*r+1) (ok : planOK B p) : False := by
  obtain ⟨_,_,_,_,_,_,_,first,second,rest⟩ := ok
  obtain ⟨j,pj,bad⟩ := actualFailure g.frame g.cliqueCap hr numV g.gate g.choose g.pos
  change reserve G r π e j < inboundMass G P r (routed D Y p.t e) π e j at bad
  have pay : inboundMass G P r (routed D Y p.t e) π e j ≤ reserve G r π e j := by
    by_cases d : j=D
    · subst j
      exact g.closeFirst numV first
    by_cases y : j=Y
    · subst j
      exact g.direct (C:=p.second) (A:=p.secondFees) pj (by rw [bandY g.fit.diff];exact second)
    have tag : band D Y j=.rest := by rw [band,if_neg d,if_neg y]
    exact g.direct (C:=p.rest) (A:=p.restFees) pj (by rw [tag];exact rest)
  grind

theorem boxImpossible (F : Frame G P r) (K : cap G (allV V) r)
    (hr : 999 ≤ r) (numV : num V=r*r+1)
    (unit : e*((r-1:Int):Rat)=1) (pe : 0 < e) (ce : e ≤ B.E) (ce₂ : e+e*e ≤ B.ε)
    (f : Fits B P D Y (deficit G P r e)) (w : cheapest G P π)
    {p : Plan} (ok : planOK B p)
    (raw : ∀ i, P i →
      let S := p.L.get (band D Y i)
      2*missing G π e i ≤ 2*S.u*owned G P π e i+owned G P π e i*owned G P π e i+
        2*S.k*deficit G P r e i) : False := by
  refine Regions.reject (π:=π) (D:=D) (Y:=Y) (p:=p) (G:=G) (P:=P) (e:=e) ?_ hr numV ok
  refine ⟨F,K,unit,pe,ce,f,boxGate F unit pe ce ce₂ f ok.1,w,?_⟩
  obtain ⟨_,c₁,q₁,c₂,q₂,c₃,q₃,_⟩ := ok
  intro i pi
  refine boundClass F numV w (Rat.le_of_lt pe) unit pi ce ?_ ?_ (raw i pi)
  · cases band D Y i
    · exact c₁
    · exact c₂
    · exact c₃
  by_cases d : i=D
  · subst i
    rw [bandD,Table.get,q₁]
    exact f.peak.2
  by_cases y : i=Y
  · subst i
    rw [bandY f.diff,Table.get,q₂]
    exact f.next.2
  rw [band,if_neg d,if_neg y,Table.get,q₃]
  exact f.rest i pi d y

end Private617.Rank
set_option pp.fullNames true in
#print axioms Private617.Rank.Regions.splitAtFirst
set_option pp.fullNames true in
#print axioms Private617.Rank.boxImpossible
