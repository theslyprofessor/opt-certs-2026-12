/- Derived from RankSplit.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Adapted imports and estimates for the three-row argument in the 1,760 proof. -/
import LowNewRankTotals
import RankCap

/-! Terminal split certificate. Only the two offered prices and a
    certified upper bound for y/A vary across the owner intervals.
    All other tests are exact rationals and need no rounded slacks. -/
noncomputable section
open Classical FixGraph FixGraph.Front FixGraph.Front.Replacement FixGraph.Front.Route
namespace Private617.Rank
set_option maxHeartbeats 5800000
set_option maxRecDepth 14000

structure Prices where
  A : Rat
  L : Rat
  T : Rat

def slabTest (a b y t β θ err : Rat) (p : Piece Prices) : Prop :=
  let κ := 1-θ
  let X := κ*min p.data.A p.data.L-(κ+θ*b)
  let Y := κ*max 0 (p.data.L-p.data.A)
  let n := obstruct t β p.hi
  let s := max 0 (max (a-p.hi) n)
  let m := max 0 (n+p.lo-b)
  0 < p.data.A ∧ y ≤ p.data.A*p.data.T ∧ 0 ≤ X ∧
    err ≤ (κ+θ*a)*s+X*m+Y*max 0 (m-p.data.T)

instance (a b y t β θ err : Rat) (p : Piece Prices) :
    Decidable (slabTest a b y t β θ err p) := by
  unfold slabTest; infer_instance

def splitTest (a b y t β θ err v : Rat) (ps : List (Piece Prices)) : Bool :=
  covers 0 v ps && ps.all (fun p => decide (slabTest a b y t β θ err p))

theorem splitTerminal {a b t y β θ err v o D U s m c S M e mY mL B K bound : Rat}
    {ps : List (Piece Prices)}
    (pe : 0 < e) (pa : 0 ≤ a) (lo : a ≤ D) (hi : D ≤ b)
    (po : 0 ≤ o) (oCap : o ≤ bound)
    (hs : 0 ≤ s) (owner : 2*s ≤ 2*b*(1+K)-2*B*o+o*o)
    (pu : 0 ≤ U) (env : Envelope (t-o) U s)
    (cost : c ≤ β*U)
    (cap : CapOK t B β b K bound v)
    (row : s = m+D-o) (balance : M = S+s+e-m) (parts : m = mY+mL)
    (pY : 0 ≤ mY) (pL : 0 ≤ mL)
    (cross : c ≤ θ*(M+D*(m-s-e))+err)
    (hθ : 0 ≤ θ) (lt : θ < 1)
    (test : splitTest a b y t β θ err v ps = true)
    (price : ∀ p ∈ ps, p.lo ≤ o → o ≤ p.hi → slabTest a b y t β θ err p →
      mY ≤ p.data.T ∧ M-c ≤ (1-θ)*(S-(p.data.A*mY+p.data.L*mL))) :
    c ≤ s := by
  apply Classical.byContradiction
  intro no
  have ov := capAtFailure oCap owner pu env (show s < c by grind) cost cap
  simp only [splitTest,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at test
  obtain ⟨p,hp,pl,ph⟩ := coversGet test.1 po ov
  have ok := test.2 p hp
  obtain ⟨cp,credit⟩ := price p hp pl ph ok
  let n := obstruct t β p.hi
  have ll : 0 ≤ 1-θ+θ*a := by
    have := Rat.mul_nonneg hθ pa
    grind
  have yy : 0 ≤ (1-θ)*max 0 (p.data.L-p.data.A) :=
    Rat.mul_nonneg (by grind) (by grind)
  apply no
  refine rejectSlab (n:=n) (s₀:=max 0 (max (a-p.hi) n)) (m₀:=max 0 (n+p.lo-b))
    pu env cost hs pl ph ⟨lo,hi⟩ ?_ Rat.le_refl Rat.le_refl (by grind)
    row balance parts pY pL cp credit cross hθ lt (Rat.le_trans pa lo) pe
    ll Rat.le_refl Rat.le_refl ok.2.2.1 Rat.le_refl yy Rat.le_refl ok.2.2.2
  dsimp only [n,obstruct,loss]
  grind

variable {V : Type} [Space V]
variable {G : Graph V} {P : V → Prop} {π : V → V} {τ : V → V → Rat}
variable {r : Int} {D Y : V} {e : Rat}

def PaidAt (G : Graph V) (P : V → Prop) (r : Int) (τ : V → V → Rat)
    (π : V → V) (e : Rat) (D Y : V) (θ : Rat) (p : Piece Prices) : Prop :=
  ∀ j, senders P D j →
    (if j=Y then (1-θ)*p.data.A else (1-θ)*p.data.L)*toll G P r τ π e D j +
      ordinaryIn G P r τ π e D j ≤ (1-θ)*reserve G r π e j

/-- A fully normalized split at the actual receiver. Neither the row
    balance, the class balance, nor the capacity mY≤y/A is an input. -/
theorem actualSplit (F : Frame G P r) (K : cap G (allV V) r) (numV : num V = r*r+1)
    (pe : 0 < e) (unit : e*((r-1:Int):Rat)=1)
    (gate : Gates G P r τ) (w : cheapest G P π)
    (pD : P D) (pY : senders P D Y)
    {a b t y β θ err v U B k bound : Rat} {ps : List (Piece Prices)}
    (pa : 0 ≤ a) (lo : a ≤ deficit G P r e D) (hi : deficit G P r e D ≤ b)
    (sY : reserve G r π e Y ≤ y)
    (oCap : owned G P π e D ≤ bound)
    (owner : 2*reserve G r π e D ≤ 2*b*(1+k)-2*B*owned G P π e D+
      owned G P π e D*owned G P π e D)
    (pu : 0 ≤ U) (env : Envelope (t-owned G P π e D) U (reserve G r π e D))
    (cost : inboundMass G P r τ π e D ≤ β*U)
    (cap : CapOK t B β b k bound v)
    (cross : inboundMass G P r τ π e D ≤ θ*(rows (senders P D) (missing G π e)+
        deficit G P r e D*(missing G π e D-reserve G r π e D-e))+err)
    (hθ : 0 ≤ θ) (lt : θ < 1)
    (test : splitTest a b y t β θ err v ps = true)
    (price : ∀ p ∈ ps, p.lo ≤ owned G P π e D → owned G P π e D ≤ p.hi →
        PaidAt G P r τ π e D Y θ p) :
    inboundMass G P r τ π e D ≤ reserve G r π e D := by
  have nn := Rat.le_of_lt pe
  refine splitTerminal pe pa lo hi (ownedPos G P π nn D) oCap (reservePos F π nn D)
    owner pu env cost cap (reserveEq w unit D) (ordinaryBalance F numV w unit pD)
    (firstParts F K gate w pD pY e) (tollPos G P r τ π nn D Y)
    (qNonneg (fun i _ => tollPos G P r τ π nn D i)) cross hθ lt test ?_
  intro p hp pl ph check
  have pay := price p hp pl ph
  have q := pay Y pY
  rw [if_pos rfl] at q
  exact ⟨secondCap G P r τ π D Y nn (by grind) check.1 q sY check.2.1,
    ordinaryPayment F K gate w pD pY pay⟩

end Private617.Rank
#print axioms Private617.Rank.splitTerminal
#print axioms Private617.Rank.actualSplit
