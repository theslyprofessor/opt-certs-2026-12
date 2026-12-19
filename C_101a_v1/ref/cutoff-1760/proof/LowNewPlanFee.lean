/- Derived from PlanFee.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Adapted imports and estimates for the three-row argument in the 1,760 proof. -/
import LowNewOwnerBounds
import LowNewRankBox

noncomputable section
open Classical FixGraph FixGraph.Front FixGraph.Front.Replacement FixGraph.Front.Route
namespace Private617.Rank
set_option maxHeartbeats 5500000
set_option maxRecDepth 30000

structure Fee where
  K : Rat
  W : Rat

inductive Payment where
  | simple (J : Rat)
  | grouped (T : Table Fee)

def feeOK (u ε Q : Rat) (g : Fee) : Prop :=
  (0 ≤ u ∧ g.K=0 ∧ Q+ε ≤ u*u) ∨
  (0 ≤ u ∧ 0 ≤ g.K ∧ ε ≤ u*u ∧ Q+ε ≤ u*(1-u) ∧ 0 ≤ g.W ∧
    Q+ε ≤ g.W*g.W ∧ 3*g.W ≤ 1 ∧
    (g.W-u)*(g.W-u)*(g.W+(u+2*g.W)/3) ≤ 4*g.K*Q*(1-2*((u+2*g.W)/3)) ∧
    2*(g.W-u)*(g.W-u)*(g.W+g.W) ≤ 9*g.K*Q*(1-2*g.W))

instance (u ε Q : Rat) (g : Fee) : Decidable (feeOK u ε Q g) := by
  unfold feeOK;infer_instance

def rates (T : Table Fee) : Table Rat := ⟨T.first.K,T.second.K,T.rest.K⟩

def paymentOK (B : Box) (b : Band) (S : Limits) : Payment → Prop
  | .simple J => 0 ≤ S.k ∧ B.E ≤ S.u ∧ S.q*J+2*B.E*B.E ≤ (S.u-B.E)*(S.u-B.E) ∧
      Others b (fun j => B.upper j ≤ J)
  | .grouped T =>
      let k := FeeSlot b (rates T)
      0 ≤ T.first.K ∧ 0 ≤ T.second.K ∧ 0 ≤ T.rest.K ∧
      B.b*k .first+B.y*k .second+(1-B.a-B.x)*T.rest.K ≤ S.k ∧
      Others b (fun j => feeOK S.u B.ε (S.q*B.upper j) (T.get j))

instance (B : Box) (b : Band) (S : Limits) (g : Payment) :
    Decidable (paymentOK B b S g) := by
  cases g <;> unfold paymentOK <;> first | infer_instance | (dsimp only; infer_instance)

variable {V : Type} [Space V] {D Y i j : V}
variable {G : Graph V} {P : V → Prop} {π : V → V} {r : Int} {e : Rat}
variable {B : Box} {s : Limits} {g : Fee}

theorem feeToOwner (F : Frame G P r) (m : cap G (allV V) r)
    (pi : P i) (pj : senders P i j) (w : cheapest G P π) (pe : 0 ≤ e)
    (unitX : e*((r-1:Int):Rat)=1) (sl : e+e*e ≤ B.ε) (sm : deficit G P r e i ≤ s.q)
    {J : Rat} (jl : deficit G P r e j ≤ J)
    (rate : feeOK s.u B.ε (s.q*J) g) :
    (∀ x, π x=i → G.adj x j → Route.loss G (sole G P i) e x ≤ s.u) ∧ 0 ≤ g.K ∨
       ∃ Q W, Rate s.u B.ε Q W g.K ∧ deficit G P r e i*deficit G P r e j ≤ Q := by
  have ni := deficitPos F pe pi
  have nj := deficitPos F pe pj.1
  have v := Rat.mul_le_mul_of_nonneg_right sm nj
  have z := Rat.mul_le_mul_of_nonneg_left jl (Rat.le_trans ni sm)
  have small := Rat.le_trans v z
  rcases rate with ⟨pu,k,cap⟩|⟨pu,pk,h,t,w0,w1,w2,w3,w4⟩
  · refine Or.inl ⟨?_,by grind⟩
    intro x a b
    obtain ⟨x0,x1⟩ := lossPair F m pi pj.1 pj.2.symm w a b e pe
    have up := (groupBalance F m pi pj.1 pj.2.symm (Z:=fun _ => False)
      (fun _ h => h.elim) e B.ε pe unitX sl).1
    change crossMass G _ _ e ≤ deficit G P r e i*deficit G P r e j+B.ε at up
    apply Classical.byContradiction
    intro bad
    let y := Route.loss G (sole G P i) e x
    have v0 : s.u < y := by unfold y;grind
    have v1 := Rat.mul_pos (show 0 < y-s.u by grind) (show 0 < y+s.u by grind)
    have v2 := Rat.mul_le_mul_of_nonneg_left x0 (show 0 ≤ y by grind)
    unfold y at v1 v2
    grind
  · exact Or.inr ⟨s.q*J,g.W,⟨pu,pk,h,t,w0,w1,w2,w3,w4⟩,small⟩

theorem fitsUpper (F : Frame G P r) (pe : 0 ≤ e)
    (f : Fits B P D Y (deficit G P r e)) (pi : P i) :
    0 ≤ deficit G P r e i ∧ deficit G P r e i ≤ B.upper (band D Y i) := by
  refine ⟨deficitPos F pe pi,?_⟩
  by_cases d : i=D
  · subst i
    rw [bandD]
    exact f.peak.2
  by_cases y : i=Y
  · subst i
    rw [bandY f.diff]
    exact f.next.2
  rw [band,if_neg d,if_neg y]
  exact f.rest _ pi d y

theorem getRate (S : Table Fee) (b : Band) :
    (S.get b).K=(rates S).get b := by cases b <;> rfl

theorem payRow (F : Frame G P r) (m : cap G (allV V) r) (pi : P i)
    (w : cheapest G P π) (pe : 0 ≤ e) (unit : e*((r-1:Int):Rat)=1)
    (ce : e ≤ B.E) (sl : e+e*e ≤ B.ε)
    (f : Fits B P D Y (deficit G P r e))
    (sq : s.q=B.upper (band D Y i)) {Yp : Payment} (ok : paymentOK B (band D Y i) s Yp) :
    2*missing G π e i ≤ 2*s.u*owned G P π e i+owned G P π e i*owned G P π e i+
      2*s.k*deficit G P r e i := by
  have sm := (fitsUpper F pe f pi).2
  rw [←sq] at sm
  cases Yp with
  | simple J =>
    obtain ⟨pk,lo,up,h⟩ := ok
    have otherJ (j : V) (pj : P j) (ji : j≠i) : deficit G P r e j ≤ J :=
      Rat.le_trans (fitsUpper F pe f pj).2 (Others.accept h f.diff ji)
    have v := simpleOwner F m pe w pi ce sm otherJ lo up
    have t := Rat.mul_nonneg pk (deficitPos F pe pi)
    grind
  | grouped T =>
    obtain ⟨p,q,t,limit,test⟩ := ok
    have kp (b : Band) : 0 ≤ (rates T).get b := by
      cases b
      · exact p
      · exact q
      · exact t
    have lim := Rat.le_trans (classSum F pe unit f pi (rates T) kp) limit
    refine highOwner F m pi w pe unit sl (K:=fun j => (rates T).get (band D Y j)) ?_ lim
    intro j pj
    rw [←getRate]
    exact feeToOwner F m pi pj w pe unit sl sm (fitsUpper F pe f pj.1).2
      (Others.accept test f.diff pj.2)

def completeCheck (B : Box) (p : Plan) (fees : Table Payment) : Prop :=
  planOK B p ∧ paymentOK B .first p.L.first fees.first ∧
    paymentOK B .second p.L.second fees.second ∧
    paymentOK B .rest p.L.rest fees.rest

instance (B : Box) (p : Plan) (fees : Table Payment) : Decidable (completeCheck B p fees) := by
  unfold completeCheck;infer_instance

theorem verifiedPlan (F : Frame G P r) (K : cap G (allV V) r)
    (hr : 999 ≤ r) (numV : num V=r*r+1)
    (unit : e*((r-1:Int):Rat)=1) (pe : 0 < e) (ce : e ≤ B.E) (ce₂ : e+e*e ≤ B.ε)
    (f : Fits B P D Y (deficit G P r e)) (p : Plan) (fees : Table Payment)
    (plan : completeCheck B p fees) : False := by
  obtain ⟨w,cheap⟩ := allocate F
  obtain ⟨ok,first,second,rest⟩ := plan
  refine boxImpossible F K hr numV unit pe ce ce₂ f cheap ok ?_
  intro i pi S
  refine payRow F K pi cheap (Rat.le_of_lt pe) unit ce ce₂ f (s:=S)
    (Yp:=fees.get (band D Y i)) ?_ ?_
  · obtain ⟨_,_,q₁,_,q₂,_,q₃,_⟩ := ok
    unfold S
    cases band D Y i
    · exact q₁
    · exact q₂
    · exact q₃
  · unfold S
    cases band D Y i
    · exact first
    · exact second
    · exact rest

end Private617.Rank
set_option pp.fullNames true in
#print axioms Private617.Rank.verifiedPlan
