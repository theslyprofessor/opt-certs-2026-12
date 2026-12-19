/- Derived from Payment.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Adapted imports and estimates for the three-row argument in the 1,760 proof. -/
import LowNewOwners
noncomputable section
open Classical
namespace FixGraph.Front
set_option maxHeartbeats 3200000
variable {V : Type} [Space V]
variable {G : Graph V} {P A B W : V → Prop} {r : Int} {i : V}

variable {f : V → V}

theorem contactBound (a : P i) (w : ∀ v, Owner G P r v (f v)) (x : V) :
    size (misses G (cell f i) x) ≤ size (misses G (sole G P i) x) + size (extra G P f i) := by
  rw [missCut (cellCut a w)]
  exact Int.add_le_add_left (sizeMono fun _ p => p.1) _

theorem debtActive (h : Frame G P r) (hr : 999 ≤ r) (b : Small G P r)
    (m : cap G (allV V) r) (a : P i) (w : ∀ v, Owner G P r v (f v)) :
    25 * debt G (cell f i) ≤ 12*r*size (active G P r f i) := by
  let Z := fun x => cell f i x ∧ Cold G P r i x
  have c : ∀ x, I (cell f i x) = I (Z x) + I (active G P r f i x) := by
    intro x;by_cases p : Cold G P r i x <;> simp [Z,active,I,p]
  have own (x : V) (p : cell f i x) : Owner G P r x i := by
    rw [←show f x=i from p];exact w x
  have q : clique G Z := fun x y p t =>
    coldClique h m hr a (own x p.1).2.1 (own y t.1).2.1 p.2 t.2
  have u : ∀ x, active G P r f i x → 25*size (misses G (cell f i) x) ≤ 6*r := by
    intro x p
    have := contactBound a w x
    have := (occupancy h hr b a w).1
    have := (own x p.1).2.2
    omega
  have := paidBy c q (by decide) u
  grind

theorem debtInbound (h : Frame G P r) (hr : 999 ≤ r) (b : Small G P r)
    (a : P i) (w : ∀ v, Owner G P r v (f v)) :
    50*(r-1)*(size (cell f i)-r) + 12*r*size (inbound G P r f i)
      ≤ 25*debt G (cell f i) := by
  let H := inbound G P r f i
  let W := fun x => cell f i x ∨ H x
  let o := size (extra G P f i)
  have z : ∀ x, I (W x) = I (cell f i x) + I (H x) :=
    unionCut fun _ p q => q.1 p
  have u : ∀ x, H x → 25*size (misses G (cell f i) x) ≤ 13*r+25*o := by
    intro x p
    have := contactBound a w x
    have : Hot G P r x i := p.2
    unfold Hot at this;unfold o
    omega
  have cost := debtUpper z (by decide) u
  have low := debtLow h W
  rw [cutSize z] at low
  have margin : 0 ≤ 12*r-50-50*o-25*size H := by
    have := occupancy h hr b a w
    unfold o H;omega
  have t := Int.mul_nonneg margin (sz H)
  change 50*(r-1)*(size (cell f i)-r) + 12*r*size H ≤ 25*debt G (cell f i)
  grind

theorem cellBound (h : Frame G P r) (hr : 999 ≤ r) (b : Small G P r)
    (m : cap G (allV V) r) (a : P i) (w : ∀ v, Owner G P r v (f v)) :
    50*(r-1)*(size (cell f i)-r) + 12*r*size (inbound G P r f i)
      ≤ 12*r*size (active G P r f i) :=
  Int.le_trans (debtInbound h hr b a w) (debtActive h hr b m a w)
end FixGraph.Front
set_option pp.fullNames true in
#print axioms FixGraph.Front.cellBound
