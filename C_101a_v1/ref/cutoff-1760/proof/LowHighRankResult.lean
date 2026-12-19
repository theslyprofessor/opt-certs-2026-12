/- SPDX-License-Identifier: Apache-2.0
Adapted from Robert F. Tilley Jr., G-14, Inc., A uniform cutoff of 1,900 for the
Erdős–Gyárfás balanced-colouring conjecture, v1.0, DOI 10.5281/zenodo.25251931.
New rational plans and interval cover for the 1,760 proof.
-/
/- Derived from RankResult.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Adapted for a third deficit above 36/1000 at r ≥ 1750. -/
import LowHighRankDeck
import LowNewRanked

/-! The graph reduction takes the actual ranking. The only finite
    certificate input is HighDeck, a statement about three rational numbers.
    The third entry must exceed 36/1000 when rescaled by r − 1. -/
open FixGraph FixGraph.Front
namespace Private617.Rank
set_option maxHeartbeats 5500000
set_option maxRecDepth 18000

theorem highScaleExists {r : Int} (hr : 1750 ≤ r) :
    ∃ e : Rat, e*((r-1:Int):Rat)=1 ∧ 0 < e ∧
      e ≤ 572/1000000 ∧ e+e*e ≤ 573/1000000 := by
  let n : Rat := ((r-1:Int):Rat)
  have pn : (1749:Rat) ≤ n := by
    simpa only [Rat.intCast_ofNat] using
      Rat.intCast_le_intCast.mpr (show (1749:Int) ≤ r-1 by omega)
  have pe := Rat.inv_pos.mpr (show 0 < n by grind)
  have one : n⁻¹*n=1 := by rw [Rat.mul_comm,Rat.mul_inv_cancel _ (by grind)]
  have nn := Rat.le_of_lt pe
  have pp := Rat.mul_le_mul_of_nonneg_left pn nn
  have small : n⁻¹ ≤ 572/1000000 := by grind
  have z := Rat.mul_le_mul_of_nonneg_left small nn
  exact ⟨n⁻¹,one,pe,small,by grind⟩

variable {V : Type} [Space V] {P : V → Prop} {G : Graph V}
variable {r : Nat} {b : Nat → Int}

theorem HighDeck.three (cover : HighDeck (1/10) (364/1000) (36/1000) (200/1000))
    (F : Frame G P r) (K : cap G (allV V) r) (hr : 1750 ≤ r)
    (numV : num V=(r:Int)*r+1)
    (ranked : Ranking P (fun i => (r:Int)-size (sole G P i)) r b)
    (hz : 36*((r:Int)-1) < 1000*b 2) :
    436*((r:Int)-1) < 1000*rawSum b 3 := by
  apply Classical.byContradiction
  intro no
  obtain ⟨e,unit,pe,ce,ce₂⟩ := highScaleExists (show 1750 ≤ (r:Int) by omega)
  let d := fun i => e*(b i:Rat)
  have nn := Rat.le_of_lt pe
  have pos : 36/1000 < d 2 := by
    have h := Rat.mul_lt_mul_of_pos_left (Rat.intCast_lt_intCast.mpr hz) pe
    simp only [Rat.intCast_mul,Rat.intCast_ofNat] at h
    unfold d
    grind
  have mono (i j : Nat) (h : i ≤ j) : d j ≤ d i :=
    Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr (ranked.desc i j h)) nn
  have total : d 0+d 1+d 2 ≤ 436/1000 := by
    have q : 1000*(b 0+b 1+b 2) ≤ 436*((r:Int)-1) := by
      simp only [rawSum] at no
      omega
    have h := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr q) nn
    simp only [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_ofNat] at h
    unfold d
    grind
  obtain ⟨B,p,fees,test,u,v,lD,hD,lY,hY,hZ⟩ :=
    cover.cover pos (mono 1 2 (by decide)) (mono 0 1 (by decide)) total
  obtain ⟨Q,q0,step,_⟩ := ranked.trace
  obtain ⟨D,pd,_,eD,q1⟩ := step 0 (by omega)
  obtain ⟨Y,py,_,eY,q2⟩ := step 1 (by omega)
  obtain ⟨Z,_,third,eZ,_⟩ := step 2 (by omega)
  rw [q0] at pd q1
  rw [q1] at py q2
  rw [q2] at third
  refine verifiedPlan F K (by omega) numV unit pe (by rw [u];exact ce)
    (by rw [v];exact ce₂) (D:=D) (Y:=Y) ?_ p fees test
  refine ⟨pd,py.1,Ne.symm py.2,?_,?_,?_⟩
  · unfold deficit
    rw [←eD]
    exact ⟨lD,hD⟩
  · unfold deficit
    rw [←eY]
    exact ⟨lY,hY⟩
  intro i pi id iy
  have a := third i ⟨⟨pi,id⟩,iy⟩
  have m := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr a) nn
  unfold d at hZ
  rw [eZ] at hZ
  exact Rat.le_trans m hZ

end Private617.Rank
set_option pp.fullNames true in
#print axioms Private617.Rank.HighDeck.three
