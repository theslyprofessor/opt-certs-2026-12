import Support
noncomputable section
open Classical
namespace FixGraph.Front
set_option maxHeartbeats 1600000
variable {V : Type} [Space V]

theorem maximize {A : Type} (P : A → Prop) (s : A → Int) (u : Int)
    (bound : ∀ a, P a → s a ≤ u) (f : ∃ a, P a) :
    ∃ a, P a ∧ ∀ b, P b → s b ≤ s a := by
  obtain ⟨a,pa⟩ := f
  suffices aux : ∀ n : Nat, u - s a ≤ (n : Int) →
      ∃ x, P x ∧ ∀ b, P b → s b ≤ s x from aux (u-s a).toNat (by omega)
  intro n
  induction n generalizing a with
  | zero =>
    intro h
    exact ⟨a,pa,fun b pb => by have := bound b pb; omega⟩
  | succ n ih =>
    intro h
    by_cases k : ∃ b, P b ∧ s a < s b
    · obtain ⟨b,pb,t⟩ := k
      exact ih b pb (by omega)
    · exact ⟨a,pa,fun b pb => Int.le_of_not_gt fun t => k ⟨b,pb,t⟩⟩

structure Free (G : Graph V) (W A : V → Prop) : Prop where
  inside : ∀ x, A x → W x
  sep : ∀ x y, A x → A y → G.adj x y → x=y

structure Best (G : Graph V) (W A : V → Prop) : Prop extends Free G W A where
  largest : ∀ B, Free G W B → size B ≤ size A
  lightest : ∀ B, Free G W B → size B = size A → onS A (deg G W) ≤ onS B (deg G W)

theorem existsBest (G : Graph V) (W : V → Prop) : ∃ A, Best G W A := by
  have small : Free G W (fun _ => False) := ⟨by simp,by simp⟩
  obtain ⟨A,h,mx⟩ := maximize (Free G W) size (num V) (fun b _ => szNum b) ⟨_,small⟩
  obtain ⟨B,⟨hb,e⟩,mn⟩ := maximize (fun X => Free G W X ∧ size X = size A)
    (fun X => -onS X (deg G W)) 0
    (fun X _ => by
      have h0 : 0 ≤ onS X (deg G W) := nonneg fun _ => Int.mul_nonneg (nn _) (dn _ _ _)
      omega)
    ⟨A,h,rfl⟩
  refine ⟨B,hb,?_,?_⟩
  · intro C p;rw [e];exact mx C p
  · intro C p k;have z := mn C ⟨p,k.trans e⟩;omega

variable {G : Graph V} {W A : V → Prop}

omit [Space V] in
theorem enlarge (h : Free G W A) {x : V} (hx : W x)
    (na : ∀ i, A i → ¬G.adj x i) : Free G W (fun y => A y ∨ y=x) := by
  constructor
  · rintro y (p|rfl)
    · exact h.inside y p
    · exact hx
  · intro u v p q a
    rcases p with p|p <;> rcases q with q|q
    · exact h.sep _ _ p q a
    · subst v;exact False.elim (na _ p (G.sym a))
    · subst u;exact False.elim (na _ q a)
    · exact p.trans q.symm

def sole (G : Graph V) (A : V → Prop) (i x : V) : Prop :=
  G.adj x i ∧ ∀ j, A j → G.adj x j → j=i

theorem bestCovers (h : Best G W A) {x} (wx : W x) : ∃ i, A i ∧ G.adj x i := by
  apply Classical.byContradiction; intro c
  have a := h.largest _ (enlarge h.toFree wx (fun i hi t => c ⟨i,hi,t⟩))
  rw [addPoint _ _ (fun t => c ⟨x,t,G.refl x⟩)] at a
  omega

omit [Space V] in
theorem dropPoint (A : V → Prop) (i : V) (p : A i) :
    ∀ z, I (A z) = I (A z ∧ z ≠ i) + I (z=i) := by
  intro z
  by_cases e : z=i
  · subst z;simp [p,I]
  · simp [e,I]

theorem rowExchange (h : Best G W A) {i x : V} (a : A i)
    (wx : W x) (sx : sole G A i x) :
    deg G W i ≤ deg G W x ∧ ∀ y, W y → sole G A i y → G.adj x y := by
  let B := fun y => A y ∧ y≠i
  have b : Free G W B := ⟨fun _ p => h.inside _ p.1,fun _ _ p q => h.sep _ _ p.1 q.1⟩
  have nx : ¬B x := fun p => p.2 (sx.2 x p.1 (G.refl x))
  have g := enlarge b wx (fun j p e => p.2 (sx.2 j p.1 e))
  have n : size A = size B + 1 := by
    have t := cutSize (A:=B) (B:=fun z => z=i) (dropPoint A i a)
    exact t.trans (congrArg (fun k => size B + k) (sing i))
  have k : size (fun z => B z ∨ z=x) = size A := (addPoint B x nx).trans n.symm
  constructor
  · have t := h.lightest _ g k
    rw [cut (A:=B) (B:=fun z => z=i) (dropPoint A i a), onOne,cut (plusOne nx),onOne] at t
    omega
  · intro y wy sy
    apply Classical.byContradiction; intro s
    have e : y≠x := by intro c; subst y;exact s (G.refl x)
    have p : ¬(B y ∨ y=x) := by
      rintro (a'|a')
      · exact a'.2 (sy.2 y a'.1 (G.refl y))
      · exact e a'
    have v := h.largest _ (enlarge g wy (by
      rintro j (a'|rfl) t
      · exact a'.2 (sy.2 _ a'.1 t)
      · exact s (G.sym t)))
    rw [addPoint _ y p,k] at v
    omega

end FixGraph.Front
