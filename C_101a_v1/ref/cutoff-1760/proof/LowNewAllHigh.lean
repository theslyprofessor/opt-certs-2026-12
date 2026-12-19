/- Derived from AllHigh.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Adapted imports and estimates for the three-row argument in the 1,760 proof. -/
import LowNewPackFee
import LowNewRevenue
noncomputable section
open Classical
namespace FixGraph.Front.Route
open FixGraph.Front.Replacement
set_option maxHeartbeats 5100000
set_option maxRecDepth 30000
variable {V : Type} [Space V]
variable {G : Graph V} {P : V → Prop} {i : V} {r : Int} {π : V → V}

def other (P : V → Prop) (i j : V) := P j ∧ j ≠ i
def rowLoss (G : Graph V) (P : V → Prop) (e u : Rat) (i x : V) :=
  e*(loss G (sole G P i) e x-u)

theorem ownerPrice (F : Frame G P r) (m : cap G (allV V) r) (a : P i)
    (w : cheapest G P π) {e ε u : Rat} (pe : 0 ≤ e)
    (unit : e*((r-1:Int):Rat)=1) (sl : e+e*e ≤ ε)
    {K : V → Rat}
    (rate : ∀ j, other P i j →
       (∀ x, π x=i → G.adj x j → loss G (sole G P i) e x ≤ u) ∧ 0 ≤ K j ∨
       ∃ Q W, Rate u ε Q W (K j) ∧ prod (sole G P i) (sole G P j) e r ≤ Q) :
    rows (extra G P π i) (rowLoss G P e u i) ≤
      rows (other P i) (fun j => prod (sole G P i) (sole G P j) e r*K j)+
      spare G (extra G P π i) e := by
  let H := fun j x => extra G P π i x ∧ G.adj x j ∧ u < loss G (sole G P i) e x
  have ni (x : V) (q : extra G P π i x) : G.adj x i := by
    have ne := (w x).2.1
    rw [show π x=i from q.1] at ne
    exact ne
  apply packFee (Z:=H) pe (fun _ _ _ h => h.1)
  · intro x j k pj pk v z
    have s := twoNeighbours F a pj.1 pj.2.symm (ni x v.1) v.2.1
    exact ((s.2.2 k pk.1 z.2.1).resolve_left pk.2).symm
  · intro j pj
    rcases rate j pj with ⟨low,kn⟩|⟨Q,W,R,cap⟩
    · have h : rows (H j) (rowLoss G P e u i) = rows (H j) (fun _ => 0) := by
        apply qEq
        intro x z
        have t := low x z.1.1 z.2.1
        have s := z.2.2
        grind
      have d0 (y : V) (p : P y) :=
        Rat.mul_nonneg pe (Rat.intCast_nonneg.mpr (Int.sub_nonneg_of_le (F.limit y p)))
      have p := Rat.mul_nonneg (Rat.mul_nonneg (d0 i a) (d0 j pj.1)) kn
      have z := spareNN G (H j) e pe
      rw [h,qConst,Rat.mul_zero]
      unfold prod
      grind
    · exact highPrice F m a pj.1 pj.2.symm w pe unit sl R
        (fun _ z => ⟨z.1.1,z.2⟩) cap
  intro x q n
  obtain ⟨j,pj,ji,d⟩ := hop F a (ni x q) q.2
  have s : loss G (sole G P i) e x ≤ u := by
    apply Classical.byContradiction;intro v
    exact n j ⟨pj,ji⟩ ⟨q,d.2.1,by grind⟩
  have p := Rat.mul_le_mul_of_nonneg_left s pe
  unfold rowLoss
  grind

theorem rowMoney (F : Frame G P r) (a : P i) (w : cheapest G P π) (e u : Rat)
    {B : Rat}
    (cost : rows (extra G P π i) (rowLoss G P e u i) ≤ B+spare G (extra G P π i) e) :
    let o := e*(size (extra G P π i):Rat)
    (debt G (cell π i):Rat)*e*e ≤ 2*u*o+o*o+2*B := by
  have t := debtCut (cellSplit w i) G
  have z : debt G (sole G P i) = 0 := by
    unfold debt
    rw [cliqueVol (F.rows i a),Int.sub_self]
  rw [z,Int.zero_add,show debt G (extra G P π i) = size (extra G P π i)*size (extra G P π i)-vol G (extra G P π i) from rfl] at t
  unfold rowLoss loss spare at cost
  rw [qMul,qSub,qMul,qCast,qConst] at cost
  have h := congrArg (fun v : Int => (v:Rat)) t
  simp only [Rat.intCast_sub,Rat.intCast_mul,Rat.intCast_ofNat,Rat.intCast_add] at h
  rw [h]
  grind

end FixGraph.Front.Route
set_option pp.fullNames true in
#print axioms FixGraph.Front.Route.ownerPrice
set_option pp.fullNames true in
#print axioms FixGraph.Front.Route.rowMoney
