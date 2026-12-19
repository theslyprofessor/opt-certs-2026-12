/- Derived from Erdos617.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760Closed

noncomputable section
open Classical FixGraph

namespace Proof1760

private theorem counted {V : Type} (P : V → Prop) (xs : List V) :
    ((xs.filter (fun v => decide (P v))).length : Int) = acc (fun v => I (P v)) xs := by
  induction xs with
  | nil => rfl
  | cons v xs ih =>
    by_cases h : P v
    · rw [acc, pos h]
      simp [h, ih, Int.add_comm]
    · rw [acc, neg h]
      simp [h, ih]

/-- In every symmetric coloring of the edges on r² + 1 vertices using a
palette of r colors, some r + 1 vertices omit a color, for all r ≥ 1760. -/
theorem uniform (r : Nat) (hr : 1760 ≤ r)
    (c : Fin (r^2+1) → Fin (r^2+1) → Fin r)
    (sym : ∀ x y, x ≠ y → c x y = c y x) :
    ∃ j : Fin r, ∃ vs : List (Fin (r^2+1)),
      vs.Nodup ∧ vs.length = r+1 ∧
      ∀ x ∈ vs, ∀ y ∈ vs, x ≠ y → c x y ≠ j := by
  have sy : ∀ x y, c x y = c y x := by
    intro x y
    by_cases h : x = y
    · rw [h]
    exact sym x y h
  obtain ⟨j,W,count,absent⟩ := Balanced.cutoff1760 c sy r hr
    (by rw [finNum]; simp [Nat.pow_succ]) (finNum r)
  let vs := (Space.points (V := Fin (r^2+1))).filter (fun v => decide (W v))
  have mem : ∀ v, v ∈ vs ↔ W v := fun v => by simp [vs, Space.complete v]
  have len : (vs.length:Int) = size W := counted W Space.points
  refine ⟨j,vs,Space.unique.filter _,by omega,?_⟩
  exact fun x hx y hy ne => absent x y ((mem x).mp hx) ((mem y).mp hy) ne

end Proof1760

set_option pp.fullNames true in
#print axioms Proof1760.uniform
