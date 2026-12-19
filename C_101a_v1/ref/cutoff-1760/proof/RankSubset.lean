import RankEndpoints

/-!
Uniform-mass finite subset averaging for the rank argument. The proof is a
two-branch induction and needs no probability library, expectation axioms
or approximations. Each hard subset pays the exact complete internal-pair
allowance e² n(n-1)/2. The fractional conclusion uses the relaxed square.
-/
namespace Private617.Rank
set_option maxHeartbeats 3000000

variable {V : Type}

def total (f : V → Rat) : List V → Rat
  | [] => 0
  | x :: xs => f x + total f xs

theorem totalAdd (l : List V) (f g : V → Rat) :
    total (fun v => f v+g v) l = total f l+total g l := by
  induction l with
  | nil => simp only [total]; grind
  | cons x xs ih => simp only [total,ih]; grind

theorem totalScale (l : List V) (k : Rat) (f : V → Rat) :
    total (fun v => k*f v) l = k*total f l := by
  induction l with
  | nil => simp [total]
  | cons x xs ih => simp only [total,ih]; grind

theorem totalMono {l : List V} {f g : V → Rat}
    (h : ∀ v ∈ l, f v ≤ g v) : total f l ≤ total g l := by
  induction l with
  | nil => exact Rat.le_refl
  | cons x xs ih =>
    have a := h x (by simp)
    have b := ih (fun v hv => h v (by simp [hv]))
    simp only [total]
    grind

theorem totalEq {l : List V} {f g : V → Rat}
    (h : ∀ v ∈ l, f v = g v) : total f l = total g l := by
  exact Rat.le_antisymm (totalMono (fun v hv => by rw [h v hv]; exact Rat.le_refl))
    (totalMono (fun v hv => by rw [h v hv]; exact Rat.le_refl))

theorem totalNonneg {l : List V} {f : V → Rat}
    (h : ∀ v ∈ l, 0 ≤ f v) : 0 ≤ total f l := by
  induction l with
  | nil => exact Rat.le_refl
  | cons x xs ih =>
    have a := h x (by simp)
    have b := ih (fun v hv => h v (by simp [hv]))
    simp only [total]
    grind

private theorem shift (l : List V) (f : V → Rat) (e : Rat) :
    total (fun v => f v-e*e) l =
      total f l-e*total (fun _ => e) l := by
  induction l with
  | nil => simp only [total]; grind
  | cons x xs ih => simp only [total,ih]; grind

private theorem weightedShift (l : List V) (f p : V → Rat) (e : Rat) :
    total (fun v => p v*(f v-e*e)) l =
      total (fun v => p v*f v) l-e*total (fun v => p v*e) l := by
  induction l with
  | nil => simp only [total]; grind
  | cons x xs ih => simp only [total,ih]; grind

def AllSubsets (l : List V) (f : V → Rat) (e s : Rat) : Prop :=
  ∀ a : List V, a.Sublist l →
    let z := total (fun _ => e) a
    2*total f a ≤ 2*s+z*(z-e)

/-- The strong all-subsets hypothesis gives the fractional inequality
    valid simultaneously for every allowed choice of the weights. -/
theorem subsetAverage {l : List V} {f p : V → Rat} {e s : Rat}
    (quota : AllSubsets l f e s) (unit : ∀ x ∈ l, 0 ≤ p x ∧ p x ≤ 1) :
    let z := total (fun x => p x*e) l
    2*total (fun x => p x*f x) l ≤ 2*s+z*z := by
  induction l generalizing s f with
  | nil =>
    have q := quota [] (.refl _)
    simp only [total] at q ⊢
    grind
  | cons v l ih =>
    have u := unit v (by simp)
    have us : ∀ x ∈ l, 0 ≤ p x ∧ p x ≤ 1 :=
      fun x h => unit x (by simp [h])
    have omitted : AllSubsets l f e s :=
      fun a h => quota a (List.Sublist.cons v h)
    have taken : AllSubsets l (fun x => f x-e*e) e (s-f v) := by
      intro a h
      have q := quota (v::a) (List.Sublist.cons_cons v h)
      dsimp only [total] at q ⊢
      rw [shift]
      grind
    have b := ih omitted us
    have c := ih taken us
    dsimp only at b c
    rw [weightedShift] at c
    have y := Rat.mul_le_mul_of_nonneg_left b (show 0 ≤ 1-p v by grind)
    have z := Rat.mul_le_mul_of_nonneg_left c u.1
    have g : 0 ≤ p v*e*(p v*e) := by
      by_cases w : 0 ≤ p v*e
      · exact Rat.mul_nonneg w w
      have n : 0 ≤ -(p v*e) := by grind
      have := Rat.mul_nonneg n n
      grind
    dsimp only [total]
    grind

/-- The load is at most twice the credited endpoint mass, and
    the summed endpoint gains are at least 2τA. These are the
    two bookkeeping obligations after choosing the incident weights. -/
theorem envelopeOfSubsets {l : List V} {f p : V → Rat} {e s τ A : Rat}
    (quota : AllSubsets l f e s) (unit : ∀ x ∈ l, 0 ≤ p x ∧ p x ≤ 1)
    (pe : 0 ≤ e)
    (load : total (fun x => p x*e) l ≤ 2*A)
    (bill : 2*τ*A ≤ total (fun x => p x*f x) l) :
    Envelope τ A s := by
  let Z := total (fun x => p x*e) l
  have zn : 0 ≤ Z := totalNonneg (fun v h => Rat.mul_nonneg (unit v h).1 pe)
  change Z ≤ 2*A at load
  apply envelopeOfScale (L:=Z/2) (by grind) (by grind)
  intro k pk hk
  have good : ∀ x ∈ l, 0 ≤ k*p x ∧ k*p x ≤ 1 := by
    intro x hx
    have a := unit x hx
    have h := Rat.mul_le_mul_of_nonneg_left a.2 pk
    exact ⟨Rat.mul_nonneg pk a.1,by grind⟩
  have q := subsetAverage (p:=fun x => k*p x) quota good
  dsimp only at q
  simp only [Rat.mul_assoc k,totalScale] at q
  have v := Rat.mul_le_mul_of_nonneg_left bill pk
  unfold Z
  grind

end Private617.Rank
#print axioms Private617.Rank.subsetAverage
#print axioms Private617.Rank.envelopeOfSubsets
