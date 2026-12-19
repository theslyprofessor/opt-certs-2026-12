import Support

noncomputable section
open Classical
namespace FixGraph.Front.Replacement
set_option maxHeartbeats 3200000

variable {V U J : Type} [Space V] [Space U] [Space J]

/-- Ordered incidences of two integer load vectors. -/
def contact (E : V → V → Prop) (A B : V → Int) :=
  sum (fun z => sum (fun w => A z * I (E z w) * B w))

def totals (A : V → U → V → Int) (z : V) :=
  sum (fun x => sum (fun a => A x a z))

theorem contactLeft (E : V → V → Prop) (A : J → V → Int) (B : V → Int) :
    sum (fun j => contact E (A j) B) = contact E (fun z => sum (fun j => A j z)) B := by
  unfold contact
  rw [swap]
  apply eq
  intro z
  rw [swap]
  simp only [mulR]

theorem contactRight (E : V → V → Prop) (A : V → Int) (B : J → V → Int) :
    sum (fun j => contact E A (B j)) = contact E A (fun z => sum (fun j => B j z)) := by
  unfold contact
  rw [swap]
  apply eq
  intro z
  rw [swap]
  simp only [mul]

theorem aggregate (E : V → V → Prop) (A B : V → U → V → Int) :
    sum (fun x => sum (fun y => sum (fun a => sum (fun b =>
      contact E (A x a) (B y b))))) = contact E (totals A) (totals B) := by
  simp only [contactRight,contactLeft]
  rfl

theorem aggregateFlip (E : V → V → Prop) (A B : V → U → V → Int) :
    sum (fun x => sum (fun y => sum (fun a => sum (fun b =>
      contact E (A y b) (B x a))))) = contact E (totals A) (totals B) := by
  simp only [contactLeft,contactRight]
  rfl

theorem contactNonnegative (E : V → V → Prop) {A B : V → Int}
    (u : ∀ z, 0 ≤ A z) (v : ∀ w, 0 ≤ B w) : 0 ≤ contact E A B :=
  nonneg fun z => nonneg fun w => Int.mul_nonneg (Int.mul_nonneg (u z) (nn _)) (v w)

theorem contactOne {E : V → V → Prop} {A B : V → Int}
    (u : ∀ z, 0 ≤ A z) (v : ∀ w, 0 ≤ B w) {z w : V}
    (a : A z = 1) (b : B w = 1) (e : E z w) : 1 ≤ contact E A B := by
  have h (x y : V) : 0 ≤ A x * I (E x y) * B y :=
    Int.mul_nonneg (Int.mul_nonneg (u x) (nn _)) (v y)
  have q := single (h z) w
  rw [show A z * I (E z w) * B w = 1 by rw [a,b,pos e,Int.one_mul,Int.one_mul]] at q
  exact Int.le_trans q (single (fun x => nonneg (h x)) z)

theorem contactMono (E : V → V → Prop) {A B C D : V → Int}
    (u : ∀ z, 0 ≤ A z) (v : ∀ w, 0 ≤ B w)
    (a : ∀ z, A z ≤ C z) (b : ∀ w, B w ≤ D w) : contact E A B ≤ contact E C D := by
  apply mono
  intro z
  apply mono
  intro w
  have h := Int.mul_le_mul_of_nonneg_right (a z) (nn (E z w))
  have q := Int.mul_le_mul_of_nonneg_right h (v w)
  have r := Int.mul_le_mul_of_nonneg_left (b w)
    (Int.mul_nonneg (Int.le_trans (u z) (a z)) (nn (E z w)))
  exact Int.le_trans q r

theorem contactSym {E : V → V → Prop} (h : ∀ z w, E z w → E w z) (A B : V → Int) :
    contact E A B = contact E B A := by
  unfold contact
  rw [swap]
  apply eq
  intro z
  apply eq
  intro w
  rw [show E w z ↔ E z w from ⟨h _ _,h _ _⟩]
  grind

end FixGraph.Front.Replacement

set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.aggregate
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.aggregateFlip
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.contactMono
