/- Derived from RankTotals.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Adapted imports and estimates for the three-row argument in the 1,760 proof. -/
import LowNewRankPayment

/-! Normalized row totals for the exact split. Q consists of all pivots
    except the distinguished L. We sum over Q even when some rows are
    full, because their charges then automatically vanish. -/
noncomputable section
open Classical FixGraph FixGraph.Front FixGraph.Front.Replacement FixGraph.Front.Route
namespace Private617.Rank
set_option maxHeartbeats 5200000
set_option maxRecDepth 14000
variable {V : Type} [Space V]
variable {G : Graph V} {P : V → Prop} {π : V → V} {τ : V → V → Rat}
variable {r : Int} {j i L Y : V} {e : Rat}

theorem missingDelta (G : Graph V) (π : V → V) (unit : e*((r-1:Int):Rat)=1)
    (i : V) :
    missing G π e i-reserve G r π e i = e*((size (cell π i)-r:Int):Rat) := by
  have a := congrArg (fun t : Rat => e*t*((size (cell π i)-r:Int):Rat)) unit
  unfold missing reserve freeMass
  simp only [Rat.intCast_sub,Rat.intCast_ofNat,Rat.intCast_mul] at a ⊢
  grind

theorem partitionCell (w : cheapest G P π) :
    onS P (fun i => size (cell π i)) = num V := by
  unfold size
  rw [onSum P (fun i x => I (cell π i x))]
  have v (x : V) : onS P (fun i => I (cell π i x)) = 1 := by
    rw [onI]
    have h : size (fun i => P i ∧ cell π i x) = size (fun i => i=π x) := by
      apply szEq
      intro i
      constructor
      · exact fun p => Eq.symm p.2
      · rintro rfl
        exact ⟨(w x).1,rfl⟩
    exact h.trans (sing (π x))
  rw [FixGraph.eq v,const,Int.mul_one]

theorem ordinaryBalance (F : Frame G P r) (numV : num V = r*r+1)
    (w : cheapest G P π) (unit : e*((r-1:Int):Rat)=1) (pL : P L) :
    rows (senders P L) (missing G π e) =
      rows (senders P L) (reserve G r π e) + reserve G r π e L + e - missing G π e L := by
  have a := qEq (L:=P) (fun i _ => missingDelta G π unit i)
  rw [qSub,qMul,qCast,onSub,partitionCell w,numV,onConst,F.order,
    show r*r+1-r*r=1 by omega,Rat.intCast_ofNat,Rat.mul_one,
    rowsFocus pL (missing G π e),rowsFocus pL (reserve G r π e)] at a
  grind

theorem ordinaryTotal (F : Frame G P r) (K : cap G (allV V) r)
    (gate : Gates G P r τ) (w : cheapest G P π) (pL : P L) (e : Rat) :
    rows (senders P L) (ordinaryIn G P r τ π e L) =
      rows (senders P L) (missing G π e) - inboundMass G P r τ π e L := by
  have a := qEq (L:=senders P L) (fun i _ =>
    (rowsFocus pL (toll G P r τ π e i)).symm.trans (tollBalance F K gate w e i))
  rw [qAdd] at a
  unfold ordinaryIn inboundMass
  rw [rowsSwap (senders P L) (senders P L) (fun j i => toll G P r τ π e i j)]
  grind

theorem firstParts (F : Frame G P r) (K : cap G (allV V) r)
    (gate : Gates G P r τ) (w : cheapest G P π) (pL : P L)
    (pY : senders P L Y) (e : Rat) :
    missing G π e L = toll G P r τ π e L Y +
      rows (senders (senders P L) Y) (toll G P r τ π e L) := by
  rw [←tollBalance F K gate w,rowsFocus pL,tollSelf F K gate w,Rat.zero_add]
  exact rowsFocus pY _

theorem ordinaryPayment (F : Frame G P r) (K : cap G (allV V) r)
    (gate : Gates G P r τ) (w : cheapest G P π) (pL : P L)
    (pY : senders P L Y) {κ A B : Rat}
    (pay : ∀ j, senders P L j →
      (if j=Y then κ*A else κ*B)*toll G P r τ π e L j+
        ordinaryIn G P r τ π e L j ≤ κ*reserve G r π e j) :
    rows (senders P L) (missing G π e) - inboundMass G P r τ π e L ≤
      κ*(rows (senders P L) (reserve G r π e) -
        (A*toll G P r τ π e L Y+B*rows (senders (senders P L) Y) (toll G P r τ π e L))) :=
  aggregateOrdinary (senders P L) pY rfl rfl (ordinaryTotal F K gate w pL e) pay

theorem secondCap (G : Graph V) (P : V → Prop) (r : Int) (τ : V → V → Rat)
    (π : V → V) (L Y : V) {κ A y T : Rat} (pe : 0 ≤ e) (pk : 0 < κ) (pa : 0 < A)
    (price : κ*A*toll G P r τ π e L Y+ordinaryIn G P r τ π e L Y ≤ κ*reserve G r π e Y)
    (cap : reserve G r π e Y ≤ y) (test : y ≤ A*T) :
    toll G P r τ π e L Y ≤ T := by
  have h : 0 ≤ ordinaryIn G P r τ π e L Y :=
    qNonneg (fun i _ => tollPos G P r τ π pe i Y)
  have := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans cap test) (Rat.le_of_lt pk)
  apply Rat.le_of_mul_le_mul_left _ (Rat.mul_pos pk pa)
  grind

def crossingBase (G : Graph V) (P : V → Prop) (r : Int)
    (π : V → V) (e : Rat) (L i : V) : Rat :=
  missing G π e i + deficit G P r e L * (deficit G P r e i - owned G P π e i)

theorem crossingBalance (F : Frame G P r) (numV : num V = r*r+1)
    (w : cheapest G P π) (unit : e*((r-1:Int):Rat)=1) (pL : P L) :
    rows (senders P L) (crossingBase G P r π e L) =
      rows (senders P L) (missing G π e) +
        deficit G P r e L*(missing G π e L-reserve G r π e L-e) := by
  have h : rows (senders P L) (crossingBase G P r π e L) =
      rows (senders P L) (fun i => missing G π e i +
        deficit G P r e L * (reserve G r π e i - missing G π e i)) := by
    apply qEq
    intro i _
    rw [crossingBase,reserveEq w unit]
    grind
  rw [h,qAdd,qMul,qSub]
  have a := ordinaryBalance F numV w unit pL
  rw [show rows (senders P L) (reserve G r π e) - rows (senders P L) (missing G π e) =
    missing G π e L-reserve G r π e L-e by grind]

theorem totalCross (F : Frame G P r) (numV : num V = r*r+1)
    (w : cheapest G P π) (unit : e*((r-1:Int):Rat)=1)
    (pL : P L) (pY : senders P L Y)
    {θ θY fY f z H : Rat}
    (nd : 0 ≤ crossingBase G P r π e L Y) (hi : crossingBase G P r π e L Y ≤ H)
    (pd : 0 ≤ f) (sum : rows (senders (senders P L) Y) (deficit G P r e) ≤ z)
    (hb : toll G P r τ π e Y L ≤ θY*crossingBase G P r π e L Y+fY)
    (lc : ∀ i, senders (senders P L) Y i →
        toll G P r τ π e i L ≤ θ*crossingBase G P r π e L i + f*deficit G P r e i) :
    inboundMass G P r τ π e L ≤ θ*(rows (senders P L) (missing G π e) +
      deficit G P r e L*(missing G π e L-reserve G r π e L-e)) +
      (fY+f*z+max 0 (θY-θ)*H) := by
  let T := senders (senders P L) Y
  have v := qMono lc
  rw [qAdd,qMul,qMul] at v
  have q := Rat.mul_le_mul_of_nonneg_left sum pd
  have h : rows T (fun i => toll G P r τ π e i L) ≤
      θ*rows T (crossingBase G P r π e L) + f*z := by
    unfold T
    grind
  exact aggregateCrossing (rowsFocus pY (fun i => toll G P r τ π e i L))
    ((crossingBalance F numV w unit pL).symm.trans
      (rowsFocus pY (crossingBase G P r π e L))) hb h nd hi

end Private617.Rank
#print axioms Private617.Rank.ordinaryBalance
#print axioms Private617.Rank.ordinaryPayment
#print axioms Private617.Rank.totalCross
