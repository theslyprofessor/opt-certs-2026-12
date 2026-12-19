/- Derived from AllPortions.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760Portions
noncomputable section
open Classical
namespace FixGraph.Front.Replacement
set_option maxHeartbeats 4200000
set_option maxRecDepth 60000

variable {V : Type} [Space V] {W P L : V → Prop} {G : Graph V} {k r : Int}

/-- Slopes zero and one are needed when a randomly selected set of classes
can be empty or a singleton. No hypothesis about two surviving classes. -/
theorem allSlopes (tangent : Tangents G r) (X : V → Prop) (l : Int)
    (lo : 0 ≤ l) (hi : l ≤ r) :
    vol G X ≤ (size X-l*r)*(size X-l*r) + 2*r*size X - l*r*r + r*l*(l-1) := by
  by_cases u : 2 ≤ l
  · exact tangent X l u hi
  have a : 0 ≤ debt G X := by
    rw [debtSum]
    exact nonneg fun _ => Int.mul_nonneg (nn _) (sz _)
  unfold debt at a
  have b := Int.mul_nonneg (show 0 ≤ r by omega) (sz X)
  rcases show l=0 ∨ l=1 by omega with h|h <;> rw [h] <;> grind

/-- All nonnegative integral class counts k are allowed. -/
theorem mixedAll (frame : Frame G P r) (tangent : Tangents G r)
    (heavy : HasHeavy G P L W) (subL : ∀ i, L i → P i)
    (hk : 0 ≤ k) (enough : k+size L ≤ r)
    (w : V → Rat) (bounds : ∀ i, L i → 0 ≤ w i ∧ w i ≤ 1) :
    let d := ((size W-k*r:Int):Rat)
    let b := deficit G P L r w
    let m := rows L w
    2*adjPart G P L W w + pairPart G P L w ≤ (beta G W r k:Rat) +
      (d-b)*(d-b) + (r:Rat)*(((k:Rat)+m)*((k:Rat)+m)-(k:Rat)) := by
  have suball (S : V → Prop) (h : ∀ i, S i → L i) :
      onS S (unary G P W r k) + onS S (fun i => onS S (off (binary G P r) i)) ≤
        start G W r k := by
    have szS := sz S
    have szL := sizeMono h
    have u := allSlopes tangent (group G P W S) (k+size S) (by omega) (by omega)
    rw [groupVol heavy subL h,groupSize heavy subL h r] at u
    rw [onePrice,offPrice frame (fun i si => subL i (h i si))]
    unfold start beta
    grind
  have base := weighted (f:=unary G P W r k) (g:=off (binary G P r))
    (s:=start G W r k) (fun i => by simp [off]) suball w bounds
  have q := pairPrice G P L (r:=r) (by have := sz L; omega) w
  rw [multi,linearPrice,start] at base
  simp only [Rat.intCast_sub,Rat.intCast_add,Rat.intCast_mul,Rat.intCast_ofNat] at base ⊢

  grind

theorem portionsAll (frame : Frame G P r) (tangent : Tangents G r)
    (heavy : HasHeavy G P L W) (subL : ∀ i, L i → P i)
    (hk : 0 ≤ k) (enough : k+size L ≤ r)
    (w : V → Rat) (bounds : ∀ i, L i → 0 ≤ w i ∧ w i ≤ 1)
    (s : V → Rat) (part : ∀ x, W x → 0 ≤ s x ∧ s x ≤ 1) :
    let m := rows W s
    let D := deficit G P L r w
    let T := rows L w
    2*pEdges G P L W w s + pairPart G P L w ≤
      pDebt G W s + (2*(r:Rat)-2*((k:Rat)*(r:Rat)+D))*m +
      ((k:Rat)*(r:Rat)+D)*((k:Rat)*(r:Rat)+D)-(k:Rat)*(r:Rat)*(r:Rat) +
      (r:Rat)*(((k:Rat)+T)*((k:Rat)+T)-(k:Rat)) := by
  let c := 2*(r:Rat)-2*((k:Rat)*(r:Rat)+deficit G P L r w)
  obtain ⟨t,ll,ht⟩ := corners (affFee G P L W w c) s part
  let X := fun x => W x ∧ t x=1
  have sub : ∀ x, X x → W x := fun _ p => p.1
  have atW (x : V) (wx : W x) : t x=(I (X x):Rat) := by
    rcases ht x wx with e|e <;> simp [I,X,wx,e]
  have g := mixedAll frame tangent (W:=X) (fun x ex => heavy x (sub x ex)) subL
    hk enough w bounds
  rw [pFee,pFee,pEdgesExact sub atW,pDebtExact sub atW,pSize sub atW] at ll
  unfold c at ll
  dsimp only at g ⊢
  unfold debt at ll
  unfold beta at g
  simp only [Rat.intCast_mul,Rat.intCast_sub,Rat.intCast_ofNat] at g ll
  grind

end FixGraph.Front.Replacement
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.portionsAll
