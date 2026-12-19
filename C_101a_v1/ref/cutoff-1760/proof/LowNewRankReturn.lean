/- Derived from RankReturn.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Adapted imports and estimates for the three-row argument in the 1,760 proof. -/
import LowNewRankDiscount

/-! The total crossing charge into the first row, with a separate
    slope for row two and no error term proportional to the row count. -/
noncomputable section
open Classical FixGraph FixGraph.Front FixGraph.Front.Replacement FixGraph.Front.Route
namespace Private617.Rank
set_option maxHeartbeats 5700000
set_option maxRecDepth 14000

structure ReturnCost where
  θ : Rat
  θY : Rat
  f : Rat
  fY : Rat
  H : Rat
  U : Rat
  R : Rat
  c₁ : Rat
  c₂ : Rat

def ReturnCost.amount (R : ReturnCost) (B : Box) :=
  R.fY+R.f*(1-B.a-B.x)+max 0 (R.θY-R.θ)*R.H

def returnOK (B : Box) (t : Thresholds) (L : Table Limits) (S : Discount)
    (R : ReturnCost) : Prop :=
  let v := S.u+L.second.m/2
  let A := 2*(t.toD-B.b)
  let A' := 2*(t.fromY-B.b)
  let N := 1-B.b
  0 ≤ R.θ ∧ R.θ < 1 ∧ 0 < R.θY ∧ B.b < 1 ∧ B.b < t.toD ∧ B.b < t.fromY ∧
  v ≤ 1 ∧ B.b*B.y + L.second.m*max 0 (v-B.a) ≤ R.H ∧
  L.second.m*N + S.u*A' ≤ R.θY*A'*N ∧ R.θY*B.E*(1+L.second.m+B.E) ≤ R.fY ∧
  B.E ≤ R.U ∧ B.h*B.b+2*B.E*B.E ≤ (R.U-B.E)*(R.U-B.E) ∧
  0 ≤ R.R ∧ B.E*B.b ≤ R.R*R.R ∧ B.E*L.rest.p ≤ R.c₁*A ∧ 4*B.E+R.R ≤ 2*R.c₂*N ∧
  0 ≤ R.c₁+R.c₂ ∧ (1+L.rest.m+B.E)*(R.c₁+R.c₂) ≤ R.f ∧ 0 ≤ R.f ∧
  L.rest.m*N + R.U*A ≤ R.θ*A*N

instance (B : Box) (t : Thresholds) (L : Table Limits) (S : Discount) (R : ReturnCost) :
    Decidable (returnOK B t L S R) := by
  unfold returnOK;infer_instance

variable {V : Type} [Space V] {D Y i j : V}
variable {G : Graph V} {P : V → Prop} {π : V → V} {r : Int} {e : Rat}
variable {B : Box} {t : Thresholds} {L : Table Limits} {S : Discount} {R : ReturnCost}

theorem Regions.repay (g : Regions G P r π e D Y B t L) (numV : num V=r*r+1)
    (yb : B.y ≤ B.b) (hb : B.h ≤ B.b)
    (ds : discountOK B t L S (1-R.θ) .second)
    (ok : returnOK B t L S R) :
    reserve G r π e Y ≤ B.y ∧
    inboundMass G P r (routed D Y t e) π e D ≤
      R.θ*(rows (senders P D) (missing G π e)+
        deficit G P r e D*(missing G π e D-reserve G r π e D-e)) + R.amount B := by
  obtain ⟨_,_,pt,lb,sD,sY,v,cap,sy,fy,lo,up,rp,rt,ea,eb,pos,hi,pf,sl⟩ := ok
  have pe := Rat.le_of_lt g.pos
  have f := g.fit
  have dy := f.diff
  have pd := deficitPos g.frame pe f.fst
  have py := deficitPos g.frame pe f.snd
  have pb := Rat.le_trans pd f.peak.2
  have pY : senders P D Y := ⟨f.snd,Ne.symm dy⟩
  have lim := g.holds Y f.snd
  rw [bandY dy,Table.get] at lim
  have uu : B.E ≤ S.u := ds.2.1
  have sq : B.b*B.y+2*B.E*B.E ≤ (S.u-B.E)*(S.u-B.E) := ds.2.2.1
  have raw := g.pricedOwner yb hb f.snd f.next.2 uu sq
  have m : missing G π e Y ≤ (S.u+L.second.m/2)*owned G P π e Y := by
    have h := Rat.mul_le_mul_of_nonneg_right lim.absolute lim.positive
    grind
  constructor
  · rw [reserveEq g.choose g.unit]
    have := Rat.mul_le_mul_of_nonneg_right v lim.positive
    have := f.next.2
    grind
  have mh := secondPrincipal f.peak.1 f.peak.2 f.next.2 py pb lim.positive lim.absolute m
  have cp := tollUpper g.frame g.cliqueCap g.gate g.choose f.fst pe Y
  have nn := tollPos G P r (routed D Y t e) π pe Y D
  have nd := principal (Rat.le_trans nn cp) (reservePos g.frame π pe Y) pd
    (Rat.le_trans f.peak.2 (Rat.le_of_lt lb)) (reserveEq g.choose g.unit Y)
  refine totalCross (τ:=routed D Y t e) g.frame numV g.choose g.unit f.fst pY
    nd (Rat.le_trans mh cap) pf g.lightBudget ?_ ?_
  · have a : t.fromY = chooseThresholds t D Y Y D := by
      rw [thresholdBand t dy,bandD,bandY dy,Thresholds.route,if_pos rfl]
    rw [Rat.mul_comm B.b B.y] at sq
    rw [a] at sY sy
    exact actualHeavy g.frame g.cliqueCap g.pos g.unit g.gate g.choose f.snd f.fst
      (Ne.symm dy) g.small f.peak.2 sY lb f.next.2 lim.absolute lim.absolute uu sq
      rfl rfl pt sy fy
  intro i h
  have a : t.toD = chooseThresholds t D Y i D := by
    rw [thresholdBand t dy,bandD,bandRest h,Thresholds.route,
      if_neg (show Band.rest≠Band.second by decide)]
  have light := g.holds i h.1.1
  rw [bandRest h,Table.get] at light
  rw [a] at sD ea sl
  rw [Rat.mul_comm R.f]
  exact actualLight g.frame g.cliqueCap g.pos g.unit g.gate g.choose h.1.1 f.fst
    h.1.2 g.small f.peak.2 sD lb (f.rest i h.1.1 h.1.2 h.2)
    light.absolute light.absolute light.relative lo up rp rt rfl rfl ea eb pos hi sl

end Private617.Rank
#print axioms Private617.Rank.Regions.repay
