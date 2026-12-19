/- Derived from ScalePrice.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760MixPrice
noncomputable section
open Classical Private617
namespace FixGraph.Front.Replacement
set_option maxHeartbeats 3400000
set_option maxRecDepth 60000

variable {V : Type} [Space V]
variable {G : Graph V} {P L W : V → Prop}

def totalPrice (G : Graph V) (P L W : V → Prop) (w : V → Rat) :=
  2*adjPart G P L W w + pairPart G P L w

theorem priceCast {n : Int} {m : V → Int} {w : V → Rat}
    (nm : ∀ i, (n:Rat)*w i=(m i:Rat)) (G : Graph V) (P L W : V → Prop) :
    (rowPrice G P L W n m:Rat) = (n:Rat)*((n:Rat)*totalPrice G P L W w) := by
  have adj : (onS L (fun i => m i * onS (sole G P i) (deg G W)):Rat) =
      (n:Rat)*adjPart G P L W w := by
    rw [←qCast,adjPart,←qMul]
    apply qEq
    intro i _
    rw [Rat.intCast_mul,←nm,Rat.mul_assoc]
    rfl
  have pr : (onS L (fun i => onS L (fun j =>
      m i * m j * I (i≠j) * onS (sole G P i) (deg G (sole G P j)))):Rat) =
      (n:Rat)*((n:Rat)*pairPart G P L w) := by
    rw [←qCast,pairPart,←qMul,←qMul]
    apply qEq
    intro i _
    rw [←qCast,←qMul,←qMul]
    apply qEq
    intro j _
    simp only [Rat.intCast_mul,←nm,eRow]
    grind
  unfold rowPrice totalPrice
  rw [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_mul,Rat.intCast_ofNat,adj,pr]
  grind

theorem pairNonneg (G : Graph V) (P L : V → Prop) {w : V → Rat}
    (low : ∀ i, L i → 0 ≤ w i) : 0 ≤ pairPart G P L w := by
  apply qNonneg
  intro i li
  apply qNonneg
  intro j lj
  have e : 0 ≤ eRow G P i j := by
    apply nonneg
    intro x
    exact Int.mul_nonneg (nn _) (by rw [degSize]; exact sz _)
  exact Rat.mul_nonneg
    (Rat.mul_nonneg (Rat.mul_nonneg (low i li) (low j lj)) (Rat.intCast_nonneg.mpr (nn _)))
    (Rat.intCast_nonneg.mpr e)

theorem priceLift (G : Graph V) (P L W : V → Prop) {w : V → Rat} {M : Rat}
    (low : ∀ i, L i → 0 ≤ w i) (large : 1 ≤ M) :
    M*totalPrice G P L W w ≤ totalPrice G P L W (fun i => M*w i) := by
  have adj : adjPart G P L W (fun i => M*w i) = M*adjPart G P L W w := by
    unfold adjPart
    rw [←qMul]
    exact qEq fun _ _ => Rat.mul_assoc _ _ _
  have pr : pairPart G P L (fun i => M*w i) = M*M*pairPart G P L w := by
    unfold pairPart
    rw [←qMul]
    apply qEq
    intro i _
    rw [←qMul]
    exact qEq fun _ _ => by grind
  have pp := pairNonneg G P L low
  have pq := Rat.mul_nonneg (Rat.mul_nonneg (show 0 ≤ M by grind)
    (show 0 ≤ M-1 by grind)) pp
  rw [totalPrice,totalPrice,adj,pr]
  grind

theorem priceNormalized {n : Int} {m : V → Int} {w : V → Rat}
    (nm : ∀ i, (n:Rat)*w i=(m i:Rat)) (G : Graph V) (P L W : V → Prop) (ρ : Rat) :
    (rowPrice G P L W n m:Rat)*ρ*ρ ≤
      (n:Rat)*((n:Rat)*(totalPrice G P L W w*ρ*ρ)) := by
  rw [priceCast nm]
  grind

end FixGraph.Front.Replacement
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.priceNormalized
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.priceLift
