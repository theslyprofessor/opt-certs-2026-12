/- Derived from RankFee.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Adapted imports and estimates for the three-row argument in the 1,760 proof. -/
import LowNewRankSlope
import LowNewRankClass
import RankCap

/-! A sender-wise direct-cost certificate. The same rational pieces
    prove an absolute cost for an exceptional source, or a cost per
    unit of deficit for the ordinary sources. -/
noncomputable section
open Classical FixGraph FixGraph.Front FixGraph.Front.Replacement FixGraph.Front.Route
namespace Private617.Rank
set_option maxHeartbeats 6000000
set_option maxRecDepth 14000

structure ChargePiece where
  θ : Rat
  Z : Rat
  W : Rat

structure PriceList where
  U : Rat
  R : Rat
  c₁ : Rat
  c₂ : Rat
  err : Rat
  bound : Rat
  pieces : List (Piece ChargePiece)

def priceListOK (light : Bool) (L : Limits) (E J t : Rat) (C : PriceList) : Prop :=
  let A := 2*(t-J)
  let B := 1-J
  J < t ∧ J < 1 ∧ 0 ≤ L.p ∧ E ≤ C.U ∧ L.q*J+2*E*E ≤ (C.U-E)*(C.U-E) ∧
  (if light then
    0 ≤ C.R ∧ E*J ≤ C.R*C.R ∧ E*L.p ≤ C.c₁*A ∧ 4*E+C.R ≤ 2*C.c₂*B ∧
    0 ≤ C.c₁+C.c₂ ∧ (1+L.m+E)*(C.c₁+C.c₂) ≤ C.err
   else E*(1+L.m+E) ≤ C.err)

def pricePieceOK (light : Bool) (L : Limits) (j J t : Rat) (C : PriceList)
    (p : Piece ChargePiece) : Prop :=
  let A := 2*(t-J)
  let B := 1-J
  let v := L.u+L.q*p.hi/2
  let θ := p.data.θ
  let Z := p.data.Z
  let W := p.data.W
  0 ≤ v ∧ 0 < θ ∧ L.q*p.hi*B+C.U*A ≤ θ*A*B ∧
  L.k+v*p.hi ≤ Z ∧
  L.k+v*p.lo+j*(1-p.lo) ≤ W ∧ L.k+v*p.lo+J*(1-p.lo) ≤ W ∧
  L.k+v*p.hi+j*(1-p.hi) ≤ W ∧ L.k+v*p.hi+J*(1-p.hi) ≤ W ∧
  (if light then Z ≤ C.bound ∨ θ*W+C.err ≤ C.bound
   else 0 ≤ W ∧ 0 ≤ Z ∧ (L.q*Z ≤ C.bound ∨ θ*(L.q*W+C.err) ≤ C.bound))

instance (light : Bool) (L : Limits) (E J t : Rat) (C : PriceList) :
    Decidable (priceListOK light L E J t C) := by
  cases light <;> dsimp only [priceListOK] <;> infer_instance

instance (light : Bool) (L : Limits) (j J t : Rat) (C : PriceList)
    (p : Piece ChargePiece) : Decidable (pricePieceOK light L j J t C p) := by
  cases light <;> dsimp only [pricePieceOK] <;> infer_instance

def priceCheck (light : Bool) (L : Limits) (E j J t : Rat) (C : PriceList) : Bool :=
  decide (priceListOK light L E J t C) && covers 0 L.p C.pieces &&
    C.pieces.all (fun p => decide (pricePieceOK light L j J t C p))

variable {V : Type} [Space V]
variable {G : Graph V} {P : V → Prop} {π : V → V} {z : V → V → Rat}
variable {r : Int} {j i : V} {e : Rat}

theorem directPrice (F : Frame G P r) (K : cap G (allV V) r)
    (pe : 0 < e) (unit : e*((r-1:Int):Rat)=1)
    (gate : Gates G P r (rawThreshold z e)) (w : cheapest G P π)
    (pi : P i) (pj : P j) (ij : i≠j)
    {L : Limits} {E l J t : Rat} {C : PriceList} {light : Bool}
    (sender : Holds L (deficit G P r e i) (owned G P π e i) (missing G π e i))
    (ce : e ≤ E) (dl : l ≤ deficit G P r e j) (dj : deficit G P r e j ≤ J)
    (zt : z i j = t)
    (ok : priceCheck light L E l J t C = true) :
    toll G P r (rawThreshold z e) π e i j ≤
      if light then deficit G P r e i*C.bound else C.bound := by
  subst t
  simp only [priceCheck,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨check,cov⟩,pcs⟩ := ok
  obtain ⟨strong,lj,pp,lo,up,numerics⟩ := check
  obtain ⟨ρ,pρ,hρ,mix⟩ := sender.blend pp
  obtain ⟨p,hp,pl,ph⟩ := coversGet cov pρ hρ
  obtain ⟨pv,pt,sl,zc,c₁,c₂,c₃,c₄,yes⟩ := pcs p hp
  obtain ⟨ov,mz,hw⟩ := sender.costPiece (Rat.le_trans pρ ph) mix pl ph
    dl dj (by grind) zc c₁ c₂ c₃ c₄ pv
  have tc := tollUpper F K gate w pj (Rat.le_of_lt pe) i
  have pos := Rat.le_of_lt pt
  cases light with
  | false =>
    change _ ≤ C.bound
    have er : E*(1+L.m+E) ≤ C.err := numerics
    have test : 0 ≤ p.data.W ∧ 0 ≤ p.data.Z ∧
        (L.q*p.data.Z ≤ C.bound ∨ p.data.θ*(L.q*p.data.W+C.err) ≤ C.bound) := yes
    rcases test.2.2 with a|a
    · have := Rat.mul_le_mul_of_nonneg_right sender.small test.2.1
      grind
    have rr := Rat.mul_le_mul_of_nonneg_left er pos
    have h := actualHeavy F K pe unit gate w pi pj ij ce dj strong lj sender.small
      sender.absolute ov lo up rfl rfl pt sl
      (show p.data.θ*E*(1+L.m+E) ≤ p.data.θ*C.err by grind)
    have ub := Rat.mul_le_mul_of_nonneg_right sender.small test.1
    have := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hw ub) pos
    grind
  | true =>
    change _ ≤ deficit G P r e i*C.bound
    have test : p.data.Z ≤ C.bound ∨ p.data.θ*p.data.W+C.err ≤ C.bound := yes
    rcases test with a|a
    · have := Rat.mul_le_mul_of_nonneg_left a sender.nonneg
      grind
    change 0 ≤ C.R ∧ E*J ≤ C.R*C.R ∧ E*L.p ≤ C.c₁*(2*(z i j-J)) ∧
      4*E+C.R ≤ 2*C.c₂*(1-J) ∧ 0 ≤ C.c₁+C.c₂ ∧ (1+L.m+E)*(C.c₁+C.c₂) ≤ C.err at numerics
    obtain ⟨rp,root,ea,eb,sum,hi⟩ := numerics
    have h := actualLight F K pe unit gate w pi pj ij ce dj strong lj sender.small
      sender.absolute ov sender.relative lo up rp root rfl rfl ea eb sum hi sl
    have := Rat.mul_le_mul_of_nonneg_left a sender.nonneg
    have := Rat.mul_le_mul_of_nonneg_left hw pos
    grind

end Private617.Rank
#print axioms Private617.Rank.directPrice
