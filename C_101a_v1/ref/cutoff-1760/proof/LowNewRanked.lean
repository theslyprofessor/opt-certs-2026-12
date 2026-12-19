/- Derived from Ranked.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Adapted imports and estimates for the three-row argument in the 1,760 proof. -/
import Reduced
import LowNewChain
noncomputable section
open Classical Private617
namespace FixGraph.Front
set_option maxHeartbeats 2400000
variable {V : Type} [Space V]

/-- Retain the actual residual rows at every rank, together with the rank witness. -/
structure Ranking (P : V → Prop) (f : V → Int) (r : Nat) (b : Nat → Int) : Prop where
  trace : ∃ Q : Nat → V → Prop, Q 0 = P ∧
    (∀ i, i < r → ∃ x, Q i x ∧ (∀ y, Q i y → f y ≤ f x) ∧
      b i = f x ∧ Q (i+1) = (fun z => Q i z ∧ z ≠ x)) ∧
    (∀ i, i ≤ r → size (Q i) = (r:Int) - (i:Int) ∧
      rawSum b i + onS (Q i) f = onS P f)
  nonneg : ∀ i, 0 ≤ b i
  desc : ∀ i j, i ≤ j → b j ≤ b i
  zero : ∀ i, r ≤ i → b i = 0
  total : rawSum b r = onS P f

theorem rank {P : V → Prop} {r : Nat} (f : V → Int) (n : size P = (r : Int))
    (positive : ∀ v, P v → 0 ≤ f v) : ∃ b, Ranking P f r b := by
  let top := fun (W : V → Prop) (v : V) => W v ∧ ∀ y, W y → f y ≤ f v
  have pick (W : V → Prop) (e : 0 < size W) : ∃ v, top W v := by
    obtain ⟨v,a,h⟩ := minOn (fun x => -f x) (someP e)
    exact ⟨v,a,fun y u => Int.le_of_neg_le_neg (h y u)⟩
  let rm := fun W => if h : 0 < size W then
      fun v => W v ∧ v ≠ choose (pick W h) else W
  let Q := Nat.rec (motive:=fun _ => V → Prop) P (fun _ W => rm W)
  let b := fun i => if h : 0 < size (Q i) then f (choose (pick (Q i) h)) else 0
  have short (i : Nat) {v} (z : Q (i+1) v) : Q i v := by
    change rm (Q i) v at z
    unfold rm at z;split at z
    · exact z.1
    · exact z
  have subP (i j : Nat) (t : i ≤ j) {x} (v : Q j x) : Q i x := by
    induction j with
    | zero => have a : i = 0 := by omega
              subst i;exact v
    | succ k ih =>
      by_cases e : i = k+1
      · subst i;exact v
      exact ih (by omega) (short k v)
  have step (i : Nat) (h : 0 < size (Q i)) :
      ∃ x, top (Q i) x ∧ b i = f x ∧ Q (i+1) = (fun z => Q i z ∧ z ≠ x) := by
    refine ⟨choose (pick _ h),choose_spec (pick _ h),by simp [b,h],?_⟩
    change rm (Q i) = _
    simp [rm,h]
  have running (i : Nat) (e : i ≤ r) : size (Q i) = (r:Int)-(i:Int) ∧
      rawSum b i + onS (Q i) f = onS P f := by
    induction i with
    | zero =>
      change size P = _ ∧ rawSum b 0 + onS P f = _
      simp [rawSum,n]
    | succ i ih =>
      obtain ⟨z,t⟩ := ih (by omega)
      obtain ⟨x,⟨u,_⟩,a,c⟩ := step i (by omega)
      have d := apartOne (Q i) x u
      rw [cut (A:=fun y => Q i y ∧ y≠x) (B:=fun y => y=x) (dropPoint _ x u),onOne] at t
      rw [c,rawSum,a]
      constructor <;> omega
  have valid (i : Nat) (hi : i < r) := step i (by have := (running i (by omega)).1;omega)
  have non (i : Nat) : 0 ≤ b i := by
    unfold b;split
    · rename_i h
      exact positive _ (subP 0 i (Nat.zero_le _) (choose_spec (pick _ h)).1)
    · omega
  have gone (i : Nat) (h : r ≤ i) : ∀ x, ¬ Q i x := by
    intro x z
    have a := notEmpty (x:=x) (subP r i h z)
    have := (running r (by omega)).1;omega
  have last (i : Nat) (h : r ≤ i) : b i = 0 := by
    have g : ¬ 0 < size (Q i) := fun e => by
      obtain ⟨x,u⟩ := someP e
      exact gone i h x u
    simp [b,g]
  refine ⟨b,⟨Q,rfl,?_,running⟩,non,?_,last,?_⟩
  · intro i h
    obtain ⟨x,⟨u,t⟩,a,c⟩ := valid i h
    exact ⟨x,u,t,a,c⟩
  · intro i j t
    by_cases w : j < r
    · obtain ⟨x,⟨_,z⟩,a,_⟩ := valid i (by omega)
      obtain ⟨y,⟨v,_⟩,c,_⟩ := valid j w
      rw [a,c];exact z y (subP _ _ t v)
    · rw [last j (by omega)];exact non i
  · have e : onS (Q r) f = 0 := by
      have t : onS (Q r) f = onS (Q r) (fun _ => 0) :=
        onEq fun x hx => False.elim (gone r (by omega) x hx)
      rw [t,onConst,Int.mul_zero]
    have z := (running r (by omega)).2
    rw [e,Int.add_zero] at z
    exact z
end FixGraph.Front
set_option pp.fullNames true in
#print axioms FixGraph.Front.rank
