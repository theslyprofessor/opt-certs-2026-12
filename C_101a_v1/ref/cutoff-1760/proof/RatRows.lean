import Basic
noncomputable section
open Classical
namespace FixGraph.Front.Replacement
set_option maxHeartbeats 1600000

variable {V : Type}

def racc (L : V → Prop) (f : V → Rat) : List V → Rat
  | [] => 0
  | i::is => (I (L i):Rat) * f i + racc L f is

variable [Space V] {S L : V → Prop}

def rows (L : V → Prop) (f : V → Rat) : Rat := racc L f Space.points

theorem qCast (L : V → Prop) (f : V → Int) :
    rows L (fun x => (f x : Rat)) = (onS L f : Rat) := by
  unfold rows onS sum
  induction (Space.points (V:=V)) with
  | nil => simp [racc,acc]
  | cons a l ih => simp only [racc,acc,ih,Rat.intCast_mul,Rat.intCast_add]

theorem qEq {f g : V → Rat} (h : ∀ x, L x → f x = g x) : rows L f = rows L g := by
  unfold rows
  induction (Space.points (V:=V)) with
  | nil => rfl
  | cons a l ih =>
    rw [racc,racc,ih]
    by_cases p : L a
    · rw [h a p]
    · simp [neg p]

theorem qMono {f g : V → Rat} (h : ∀ x, L x → f x ≤ g x) : rows L f ≤ rows L g := by
  unfold rows
  induction (Space.points (V:=V)) with
  | nil => exact Rat.le_refl
  | cons a l ih =>
    rw [racc,racc]
    by_cases p : L a
    · have u := h a p
      simp only [pos p,Rat.intCast_ofNat,Rat.one_mul]
      grind
    · simp [neg p] <;> grind

theorem qSub (L : V → Prop) (f g : V → Rat) :
    rows L (fun i => f i - g i) = rows L f - rows L g := by
  unfold rows
  induction (Space.points (V:=V)) with
  | nil => change (0:Rat) = 0 - 0; grind
  | cons a l ih => simp only [racc,ih]; grind

theorem qAdd (L : V → Prop) (f g : V → Rat) :
    rows L (fun i => f i + g i) = rows L f + rows L g := by
  unfold rows
  induction (Space.points (V:=V)) with
  | nil => change (0:Rat) = 0 + 0; grind
  | cons a l ih => simp only [racc,ih]; grind

theorem qMul (L : V → Prop) (c : Rat) (f : V → Rat) :
    rows L (fun i => c * f i) = c * rows L f := by
  unfold rows
  induction (Space.points (V:=V)) with
  | nil => simp [racc]
  | cons a l ih => simp only [racc,ih]; grind

theorem qRight (L : V → Prop) (f : V → Rat) (c : Rat) :
    rows L (fun i => f i * c) = rows L f * c := by
  rw [←Rat.mul_comm c (rows L f),←qMul]
  exact qEq fun i _ => Rat.mul_comm _ _

theorem qConst (L : V → Prop) (c : Rat) :
    rows L (fun _ => c) = (size L:Rat)*c := by
  unfold rows size sum
  induction (Space.points (V:=V)) with
  | nil => simp [racc,acc]
  | cons a l ih => simp only [racc,acc,ih,Rat.intCast_add]; grind

theorem qNonneg {f : V → Rat} (h : ∀ i, L i → 0 ≤ f i) : 0 ≤ rows L f := by
  have q : rows L (fun _ => 0) ≤ rows L f := qMono h
  simpa only [qConst,Rat.mul_zero] using q

theorem qRestrict (h : ∀ i, S i → L i) (f : V → Rat) :
    rows S f = rows L (fun i => (I (S i):Rat) * f i) := by
  unfold rows
  induction (Space.points (V:=V)) with
  | nil => rfl
  | cons a l ih =>
    rw [racc,racc,ih]
    by_cases p : S a
    · simp [pos p,pos (h a p)]
    · simp [neg p]

end FixGraph.Front.Replacement

set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.qRestrict
