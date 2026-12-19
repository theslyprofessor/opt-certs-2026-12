/- Derived from Seed.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Adapted imports and estimates for the three-row argument in the 1,760 proof. -/
import LowNewPayment
noncomputable section
open Classical
namespace FixGraph.Front
set_option maxHeartbeats 3200000
variable {V : Type} [Space V]
variable {G : Graph V} {P A B W : V → Prop} {r : Int} {i : V}

open Private617
variable {f : V → V}

theorem cellTotal (w : ∀ v, Owner G P r v (f v)) :
    onS P (fun i => size (cell f i)) = num V := by
  unfold size
  rw [onSum P (fun i x => I (cell f i x))]
  have u (x : V) : onS P (fun i => I (cell f i x)) = 1 := by
    rw [onI]
    have s : size (fun i => P i ∧ cell f i x) = size (fun i => i=f x) := by
      apply szEq;intro i
      constructor
      · exact fun p => Eq.symm p.2
      · rintro rfl
        exact ⟨(w x).1,rfl⟩
    exact s.trans (sing (f x))
  rw [eq u, const,Int.mul_one]

theorem chargeTotal (G : Graph V) (P : V → Prop) (r : Int) (f : V → V) :
    onS P (fun i => size (active G P r f i)) ≤ onS P (fun i => size (inbound G P r f i)) := by
  unfold size
  rw [onSum P (fun i x => I (active G P r f i x)),
      onSum P (fun i x => I (inbound G P r f i x))]
  apply mono;intro x
  rw [onI,onI]
  let A := fun i => P i ∧ active G P r f i x
  let H := fun i => P i ∧ inbound G P r f i x
  change size A ≤ size H
  have l : size A ≤ 1 := szLeOne fun i j a b =>
    (show f x=i from a.2.1).symm.trans b.2.1
  by_cases t : 0 < size A
  · obtain ⟨i,_,e,n⟩ := someP t
    have k : ∃ j, H j := by
      apply Classical.byContradiction;intro z
      apply n;intro j p u q
      exact z ⟨j,p,fun v => u (v.symm.trans e),q⟩
    obtain ⟨j,y⟩ := k
    have q : I (H j) ≤ size H := single (fun i => nn (H i)) j
    rw [pos y] at q;omega
  · have := sz H;omega

/-- A uniform small-deficit obstruction, with no external test or rounding oracle. -/
theorem barrier (h : Frame G P r) (m : cap G (allV V) r) (hr : 999 ≤ r)
    (n : num V = r*r+1) : ¬ Small G P r := by
  intro b
  let f := fun v => choose (smallOwners h m hr b v)
  have w : ∀ v, Owner G P r v (f v) := fun v => choose_spec (smallOwners h m hr b v)
  have a : onS P (fun i => 50*(r-1)*(size (cell f i)-r) + 12*r*size (inbound G P r f i))
       ≤ onS P (fun i => 12*r*size (active G P r f i)) :=
    onMono fun _ p => cellBound h hr b m p w
  rw [onAdd,onMul,onMul,onMul,onSub,onConst,h.order,cellTotal w,n] at a
  have d := Int.mul_le_mul_of_nonneg_left (chargeTotal G P r f) (show 0 ≤ 12*r by omega)
  rw [show r*r+1-r*r=1 by omega,Int.mul_one] at a
  omega

variable {C : Type} [Space C]

/-- Every colouring in the stated range either omits a colour on r+1 points
or has a ranked witness whose first private deficit exceeds a tenth of r. -/
theorem firstDeficit (c : V → V → C) (s : ∀ x y, c x y = c y x) (r : Nat)
    (hr : 999 ≤ r) (n : num V = (r:Int)*r+1) (colors : num C = (r:Int)) :
    Omission c r ∨
    (∀ h, cap (layer c s h) (allV V) r) ∧
    ∃ j P b, Frame (layer c s j) P r ∧
      Ranking P (fun i => (r:Int) - size (sole (layer c s j) P i)) r b ∧
      rawSum b r < (r:Int) ∧ (r:Int) < 10*b 0 := by
  rcases dichotomy c s r (by omega) n colors with z | ⟨caps,j,P,b,h,u,t⟩
  · exact Or.inl z
  refine Or.inr ⟨caps,j,P,b,h,u,t,?_⟩
  apply Classical.byContradiction;intro small
  apply barrier h (caps j) (by omega) n
  obtain ⟨Q,q0,step,_⟩ := u.trace
  obtain ⟨x,_,top,first,_⟩ := step 0 (by omega)
  rw [q0] at top
  intro i a
  have := top i a
  omega
end FixGraph.Front
set_option pp.fullNames true in
#print axioms FixGraph.Front.barrier
set_option pp.fullNames true in
#print axioms FixGraph.Front.firstDeficit
