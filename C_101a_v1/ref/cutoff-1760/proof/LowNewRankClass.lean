/- Derived from RankClass.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Adapted imports and estimates for the three-row argument in the 1,760 proof. -/
import RankOwners
import LowNewRankTotals

/-! Absolute and relative caps from one class of senders. -/
noncomputable section
open Classical FixGraph FixGraph.Front FixGraph.Front.Replacement FixGraph.Front.Route
namespace Private617.Rank
set_option maxHeartbeats 4300000
set_option maxRecDepth 14000

structure Limits where
  q : Rat
  m : Rat
  p : Rat
  u : Rat
  k : Rat

def limitsCheck (L : Limits) (E : Rat) : Prop :=
  0 < L.q ∧ 0 ≤ L.k ∧ L.m < 2*(1-L.u) ∧ L.m ≤ L.p*L.q ∧
  2*(1+L.k)*L.q ≤ (2*(1-L.u)-L.m)*L.m ∧
  2*(1+L.k)*L.q < (2*(1-L.u)-(1+E))*(1+E)

instance (L : Limits) (E : Rat) : Decidable (limitsCheck L E) := by
  unfold limitsCheck;infer_instance

structure Holds (L : Limits) (d o m : Rat) : Prop where
  nonneg : 0 ≤ d
  small : d ≤ L.q
  positive : 0 ≤ o
  absolute : o ≤ L.m
  relative : o ≤ L.p*d
  raw : 2*m ≤ 2*L.u*o+o*o+2*L.k*d

variable {V : Type} [Space V]
variable {G : Graph V} {P : V → Prop} {π : V → V}
variable {r : Int} {i : V} {e : Rat}

theorem deficitBudget (F : Frame G P r) (pe : 0 ≤ e) (unit : e*((r-1:Int):Rat)=1) :
    rows P (deficit G P r e) ≤ 1 := by
  have z := F.account
  have v := F.few
  have u : onS P (fun i => r-size (sole G P i)) ≤ r-1 := by omega
  unfold deficit
  rw [qMul,qCast]
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr u) pe)
    (by rw [unit];exact Rat.le_refl)

theorem ownerBudget (F : Frame G P r) (numV : num V = r*r+1)
    (w : cheapest G P π) (pe : 0 ≤ e) (unit : e*((r-1:Int):Rat)=1) (pi : P i) :
    owned G P π e i ≤ 1+e := by
  have u : onS P (fun j => size (cell π j)) =
      onS P (fun j => size (sole G P j)+size (extra G P π j)) :=
    onEq fun j _ => cutSize (cellSplit w j)
  rw [partitionCell w,numV,onAdd] at u
  have a := F.account
  rw [onSub,onConst,F.order] at a
  have b := F.few
  have g : I (P i)*size (extra G P π i) ≤ onS P (fun j => size (extra G P π j)) :=
    single (fun k => Int.mul_nonneg (nn (P k)) (sz (extra G P π k))) i
  rw [pos pi,Int.one_mul] at g
  have h : size (extra G P π i) ≤ r := by omega
  have := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr h) pe
  unfold owned
  rw [Rat.intCast_sub,Rat.intCast_ofNat] at unit
  grind

theorem boundClass (F : Frame G P r) (numV : num V = r*r+1)
    (w : cheapest G P π) (pe : 0 ≤ e) (unit : e*((r-1:Int):Rat)=1) (pi : P i)
    {E : Rat} {L : Limits} (ce : e ≤ E) (ok : limitsCheck L E)
    (sm : deficit G P r e i ≤ L.q)
    (raw : 2*missing G π e i ≤
      2*L.u*owned G P π e i+owned G P π e i*owned G P π e i+2*L.k*deficit G P r e i) :
    Holds L (deficit G P r e i) (owned G P π e i) (missing G π e i) := by
  obtain ⟨pp,pk,up,ratio,mcap,endcap⟩ := ok
  have h₁ := reserveEq w unit i
  have h₂ := reservePos F π pe i
  have ov := ownerBudget F numV w pe unit pi
  have nn := deficitPos F pe pi
  have op := ownedPos G P π pe i
  have z := ownerCaps pp nn sm op (show owned G P π e i ≤ 1+E by grind)
    pk up ratio (by grind) mcap endcap
  exact ⟨nn,sm,op,z.1,z.2,raw⟩

theorem Holds.owner {d o m s : Rat} {L : Limits} (h : Holds L d o m)
    (pk : 0 ≤ L.k) (eq : s=m+d-o) :
    2*s ≤ 2*L.q*(1+L.k)-2*(1-L.u)*o+o*o := by
  have := Rat.mul_le_mul_of_nonneg_left h.small pk
  have := h.small
  have := h.raw
  grind

theorem Holds.blend {d o m : Rat} {L : Limits} (h : Holds L d o m) (pp : 0 ≤ L.p) :
    ∃ ρ : Rat, 0 ≤ ρ ∧ ρ ≤ L.p ∧ o = d*ρ := by
  have := h.positive
  have := h.relative
  by_cases b : d=0
  · rw [b,Rat.mul_zero] at this
    exact ⟨0,by grind,pp,by grind⟩
  have p : 0 < d := by have := h.nonneg;grind
  have q : o/d*d=o := Rat.div_mul_cancel b
  exact ⟨o/d,Rat.le_of_mul_le_mul_right (by grind) p,
    Rat.le_of_mul_le_mul_right (by grind) p,by grind⟩

theorem Holds.costPiece {d o m y j J lo hi ρ v W Z : Rat} {L : Limits}
    (h : Holds L d o m)
    (ph : 0 ≤ hi) (mix : o=d*ρ) (rl : lo ≤ ρ) (rh : ρ ≤ hi)
    (yl : j ≤ y) (yh : y ≤ J)
    (up : 2*L.u+L.q*hi ≤ 2*v)
    (zc : L.k+v*hi ≤ Z)
    (a : L.k+v*lo+j*(1-lo) ≤ W) (b : L.k+v*lo+J*(1-lo) ≤ W)
    (c : L.k+v*hi+j*(1-hi) ≤ W) (f : L.k+v*hi+J*(1-hi) ≤ W)
    (pn : 0 ≤ v) :
    o ≤ L.q*hi ∧ m ≤ d*Z ∧ m+y*(d-o) ≤ d*W := by
  have cost := principalCost h.nonneg h.positive mix h.small ph rl rh yl yh h.raw up a b c f
  have u := Rat.mul_le_mul_of_nonneg_right h.small ph
  have p := Rat.mul_le_mul_of_nonneg_left rh h.nonneg
  have oc : o ≤ L.q*hi := by grind
  refine ⟨oc,?_,cost⟩
  have x := Rat.mul_le_mul_of_nonneg_left (show o ≤ d*hi by grind) pn
  have t := Rat.mul_le_mul_of_nonneg_right (show 2*L.u+o ≤ 2*v by grind) h.positive
  have w := Rat.mul_le_mul_of_nonneg_left zc h.nonneg
  have := h.raw
  grind

end Private617.Rank
#print axioms Private617.Rank.boundClass
#print axioms Private617.Rank.Holds.costPiece
