/- Derived from Volume.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Adapted imports and estimates for the three-row argument in the 1,760 proof. -/
import LowNewRevenue
noncomputable section
open Classical
namespace FixGraph.Front.Route
set_option maxHeartbeats 4200000
set_option maxRecDepth 12000
variable {V : Type} [Space V]
variable {G : Graph V} {P : V → Prop} {r : Int}
variable {i j k x y : V} {π : V → V} {τ : V → V → Rat}

/-- The actual number of crossing edges, with the two subtracted deficits retained. -/
theorem rawCross (F : Frame G P r) (w : cheapest G P π) (pj : P j) (ij : i≠j) :
    let D := r-size (sole G P i)
    let d := r-size (sole G P j)
    let o := size (extra G P π i)
    2*onS (cell π i) (deg G (sole G P j)) ≤
      debt G (cell π i)+2*(d*(D-o)+r+o-D-d) := by
  let A := cell π i
  let B := sole G P j
  let W := fun x => A x ∨ B x
  have h : ∀ x, I (W x) = I (A x) + I (B x) := by
    apply unionCut
    intro x pi q
    have e : π x=j := q.2 _ (w x).1 (w x).2.1
    exact ij ((show π x=i from pi).symm.trans e)
  have eqA : onS A (deg G W) = vol G A + onS A (deg G B) := by
    unfold vol;rw [←onAdd];exact onEq (fun x _ => degCut G h x)
  have v := F.localBound W
  have bc : clique G B := F.rows j pj
  rw [volCut G h,eqA,cliqueVol bc,cutSize h] at v
  dsimp only
  unfold A B at v
  unfold debt
  rw [cutSize (cellSplit w i)] at v ⊢
  grind

theorem crossScaled (F : Frame G P r) (w : cheapest G P π) (pj : P j) (ij : i≠j)
    (pi : P i) (e : Rat) (pe : 0 ≤ e) (unit : e*((r-1:Int):Rat)=1) :
    let D := e*((r-size (sole G P i):Int):Rat)
    let d := e*((r-size (sole G P j):Int):Rat)
    let o := e*(size (extra G P π i):Rat)
    e*e*(onS (cell π i) (deg G (sole G P j)):Rat) ≤
      (debt G (cell π i):Rat)*e*e/2+d*(D-o)+e*(1+o+e) := by
  have h := Rat.intCast_le_intCast.mpr (rawCross F w pj ij)
  have nn := Rat.intCast_nonneg.mpr (Int.sub_nonneg_of_le (F.limit j pj))
  have ni := Rat.intCast_nonneg.mpr (Int.sub_nonneg_of_le (F.limit i pi))
  have relax := Rat.le_trans h
    (show _ ≤ ((debt G (cell π i):Rat)+2*(((r-size (sole G P j):Int):Rat)*
      (((r-size (sole G P i):Int):Rat)-(size (extra G P π i):Rat))+
        (r:Rat)+(size (extra G P π i):Rat))) by
      simp only [Rat.intCast_add,Rat.intCast_sub,Rat.intCast_mul,Rat.intCast_ofNat] at *
      grind)
  have big := Rat.mul_le_mul_of_nonneg_left relax (Rat.mul_nonneg pe pe)
  have v := congrArg (fun x : Rat => e*x) unit
  dsimp only
  simp only [Rat.intCast_sub,Rat.intCast_mul,Rat.intCast_ofNat] at v big ⊢
  grind
set_option pp.fullNames true in
#print axioms rawCross
set_option pp.fullNames true in
#print axioms crossScaled
end FixGraph.Front.Route
