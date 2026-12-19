/- Derived from Colouring.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Adapted imports and estimates for the three-row argument in the 1,760 proof. -/
import LowNewRanked
noncomputable section
open Classical Private617
namespace FixGraph.Front
set_option maxHeartbeats 2400000
variable {V C : Type} [Space V] [Space C]

def layer (c : V → V → C) (sym : ∀ x y, c x y = c y x) (j : C) : Graph V where
  adj x y := x=y ∨ c x y=j
  refl _ := Or.inl rfl
  sym := by
    intro x y h
    exact h.elim (fun a => Or.inl a.symm) (fun a => Or.inr ((sym y x).trans a))

/-- An r+1 vertex set and an available colour missing from all its unordered pairs. -/
def Omission (c : V → V → C) (r : Nat) : Prop :=
  ∃ j W, size W = (r:Int)+1 ∧ ∀ x y, W x → W y → x ≠ y → c x y ≠ j

omit [Space C] in
theorem enough {c : V → V → C} (sym : ∀ x y, c x y = c y x) {r : Nat}
    (no : ¬Omission c r) (j : C) : cap (layer c sym j) (allV V) (r:Int) := by
  intro S _ sep
  have t : size (fun _ : V => False) = 0 := by simp [size,I,const]
  obtain ⟨W,⟨subW,szW⟩,big⟩ := maximize
     (fun W => (∀ x, W x → S x) ∧ size W ≤ (r:Int)+1) size ((r:Int)+1)
     (fun _ h => h.2) ⟨fun _ => False,by simp,by omega⟩
  have q : size W ≠ (r:Int)+1 := fun e =>
    no ⟨j,W,e,fun x y a b ne h => ne (sep x y (subW x a) (subW y b) (Or.inr h))⟩
  have back (x : V) (p : S x) : W x := by
    apply Classical.byContradiction; intro u
    have z := addPoint W x u
    have m := big (fun y => W y ∨ y=x)
      ⟨fun y hy => hy.elim (subW y) (fun a => a.symm ▸ p),by omega⟩
    omega
  have := sizeMono back
  omega

theorem dichotomy (c : V → V → C) (sym : ∀ x y, c x y = c y x) (r : Nat)
    (hr : 4 ≤ r) (n : num V = (r:Int)*r+1) (colors : num C = (r:Int)) :
    Omission c r ∨
     (∀ j, cap (layer c sym j) (allV V) r) ∧
     ∃ j P b, Frame (layer c sym j) P r ∧
       Ranking P (fun i => (r:Int) - size (sole (layer c sym j) P i)) r b ∧
       rawSum b r < (r:Int) := by
  by_cases g : Omission c r
  · exact Or.inl g
  have p : Paint (complete V) (layer c sym) := by
    constructor
    · intro x y h
      exact ⟨fun _ => h,fun _ => ⟨c x y,Or.inr rfl⟩⟩
    · intro i j x y h l m
      exact (l.resolve_left h).symm.trans (m.resolve_left h)
  have caps := enough sym g
  obtain ⟨j,P,h⟩ := reduce p (by omega) n colors caps
  obtain ⟨b,l⟩ := rank (fun i => (r:Int) - size (sole (layer c sym j) P i)) h.order
    (fun i w => Int.sub_nonneg_of_le (h.limit i w))
  refine Or.inr ⟨caps,j,P,b,h,l,?_⟩
  rw [l.total]
  have m := h.few
  have := h.account
  omega
end FixGraph.Front
set_option pp.fullNames true in
#print axioms FixGraph.Front.dichotomy
