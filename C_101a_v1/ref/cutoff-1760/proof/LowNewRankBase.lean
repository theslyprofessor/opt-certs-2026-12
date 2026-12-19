/- Derived from RankBase.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Adapted imports and estimates for the three-row argument in the 1,760 proof. -/
import LowNewRankBand

/-! The elementary owner inequality. This is the alternative to the
    grouped high-miss estimate and is always sufficient for the price
    tests at the two ordinary destination classes. -/
noncomputable section
open Classical FixGraph FixGraph.Front FixGraph.Front.Replacement FixGraph.Front.Route
namespace Private617.Rank
set_option maxHeartbeats 4400000
set_option maxRecDepth 14000
variable {V : Type} [Space V] {D Y i j x : V}
variable {G : Graph V} {P : V → Prop} {π : V → V} {r : Int} {e : Rat}
variable {B : Box} {t : Thresholds} {L : Table Limits}

theorem missedGuard (F : Frame G P r) (K : cap G (allV V) r)
    (pe : 0 ≤ e) (w : cheapest G P π) (pj : P j) (ji : j≠i)
    (vi : cell π i x) (xj : G.adj x j) :
    MissGuard e (deficit G P r e i) (deficit G P r e j)
      (e*(size (misses G (sole G P i) x):Rat)) := by
  have n := sz (misses G (sole G P i) x)
  refine ⟨Rat.mul_nonneg pe (Rat.intCast_nonneg.mpr n),?_⟩
  by_cases low : size (misses G (sole G P i) x) = 0
  · left
    rw [low,Rat.intCast_ofNat,Rat.mul_zero]
  right
  have a := minOwnerBound F K w vi pj ji xj (by omega)
  have h := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr a)
    (Rat.mul_nonneg pe pe)
  unfold deficit
  simp only [Rat.intCast_add,Rat.intCast_sub,Rat.intCast_mul,Rat.intCast_ofNat] at h ⊢
  grind

theorem simpleOwner (F : Frame G P r) (K : cap G (allV V) r)
    (pe : 0 ≤ e) (w : cheapest G P π) (pi : P i) {q J E U : Rat}
    (ce : e ≤ E) (d : deficit G P r e i ≤ q)
    (other : ∀ j, P j → j≠i → deficit G P r e j ≤ J)
    (lo : E ≤ U) (up : q*J+2*E*E ≤ (U-E)*(U-E)) :
    2*missing G π e i ≤ 2*U*owned G P π e i+owned G P π e i*owned G P π e i := by
  have h : rows (extra G P π i) (fun x => e*(size (misses G (sole G P i) x):Rat)) ≤
      rows (extra G P π i) (fun _ => U) := by
    apply qMono
    intro x hx
    have px := (w x).2.1
    rw [show π x=i from hx.1] at px
    obtain ⟨j,pj,ji,a⟩ := hop F pi px hx.2
    exact (missedGuard F K pe w pj ji hx.1 a.2.1).coarse pe ce
      (deficitPos F pe pi) (deficitPos F pe pj) d (other j pj ji) lo up
  rw [qMul,qCast,qConst] at h
  have a := Rat.mul_le_mul_of_nonneg_left h pe
  have b := Rat.mul_le_mul_of_nonneg_left
    (Rat.intCast_le_intCast.mpr (debtHigh G (extra G P π i))) (Rat.mul_nonneg pe pe)
  have c : debt G (sole G P i) = 0 := by rw [debt,cliqueVol (F.rows i pi),Int.sub_self]
  unfold missing owned
  rw [debtCut (cellSplit w i),c]
  simp only [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_ofNat] at b ⊢
  grind

theorem Regions.every (g : Regions G P r π e D Y B t L) (yb : B.y ≤ B.b)
    (hb : B.h ≤ B.b) (pi : P i) : deficit G P r e i ≤ B.b := by
  have a := (g.limits pi).2
  cases h : band D Y i <;> rw [h,Box.upper] at a <;> grind

theorem Regions.pricedOwner (g : Regions G P r π e D Y B t L)
    (yb : B.y ≤ B.b) (hb : B.h ≤ B.b) (pi : P i) {J U : Rat}
    (d : deficit G P r e i ≤ J)
    (lo : B.E ≤ U) (up : B.b*J+2*B.E*B.E ≤ (U-B.E)*(U-B.E)) :
    2*missing G π e i ≤ 2*U*owned G P π e i+owned G P π e i*owned G P π e i := by
  rw [Rat.mul_comm B.b J] at up
  exact simpleOwner g.frame g.cliqueCap (Rat.le_of_lt g.pos) g.choose pi g.small d
    (fun _ pj _ => g.every yb hb pj) lo up

end Private617.Rank
#print axioms Private617.Rank.simpleOwner
#print axioms Private617.Rank.Regions.pricedOwner
