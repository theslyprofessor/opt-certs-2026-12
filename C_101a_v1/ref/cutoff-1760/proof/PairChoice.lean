import Support

noncomputable section
open Classical
namespace FixGraph.Front.Replacement
set_option maxHeartbeats 3200000
set_option maxRecDepth 60000

variable {V U B : Type} [Space V] [Space U]

/-- Each group x carries a finite multiset of options σ x, indexed by
the same nonempty type U. Repetitions implement a common denominator.
The score is the numerator of the expected sum of ordered pair costs. -/
def score (F : V → V → B → B → Int) (σ : V → U → B) :=
  sum (fun x => sum (fun y => sum (fun a => sum (fun b => F x y (σ x a) (σ y b)))))

def fixedAt (σ : V → U → B) (i : V) (u : U) (x : V) (a : U) :=
  if x=i then σ i u else σ x a

variable (F : V → V → B → B → Int) (diag : ∀ x a b, F x x a b = 0)

include diag in
theorem fixAverage (σ : V → U → B) (i : V) :
    sum (fun u => score F (fixedAt σ i u)) = num U * score F σ := by
  unfold score
  rw [swap,← mul]
  apply eq
  intro x
  rw [swap,← mul]
  apply eq
  intro y
  by_cases hx : x=i
  · subst x
    by_cases hy : y=i
    · subst y
      simp [diag,const]
    · simp [fixedAt,hy,const,mul]
  · by_cases hy : y=i
    · subst y
      simp [fixedAt,hx]
      rw [swap]
      simp only [const,mul]
    · simp only [fixedAt,if_neg hx,if_neg hy,const]

include diag in
private theorem fixList (u₀ : U) (l : List V) (σ : V → U → B) :
    ∃ τ : V → U → B, score F τ ≤ score F σ ∧
      (∀ x a, ∃ b, τ x a = σ x b) ∧
      ∀ x, x ∈ l → ∀ a b, τ x a = τ x b := by
  induction l generalizing σ with
  | nil => exact ⟨σ,Int.le_refl _,fun x a => ⟨a,rfl⟩,by simp⟩
  | cons i l ih =>
    have pick : ∃ u, score F (fixedAt σ i u) ≤ score F σ := by
      apply Classical.byContradiction
      intro bad
      have worse (u : U) : score F σ < score F (fixedAt σ i u) := by
        have k : ¬score F (fixedAt σ i u) ≤ score F σ := fun g => bad ⟨u,g⟩
        omega
      have e : sum (fun _ : U => score F σ) < sum (fun u => score F (fixedAt σ i u)) :=
        strict (fun u => Int.le_of_lt (worse u)) u₀ (worse u₀)
      rw [const,fixAverage F diag σ i] at e
      omega
    obtain ⟨u,s⟩ := pick
    obtain ⟨τ,k,sub,m⟩ := ih (fixedAt σ i u)
    refine ⟨τ,Int.le_trans k s,?_,?_⟩
    · intro x a
      obtain ⟨b,h⟩ := sub x a
      by_cases p : x=i
      · subst x
        exact ⟨u,by simpa [fixedAt] using h⟩
      · exact ⟨b,by simpa [fixedAt,p] using h⟩
    · intro x hx a b
      rcases List.mem_cons.mp hx with e|e
      · subst x
        obtain ⟨j,hj⟩ := sub i a
        obtain ⟨k,hk⟩ := sub i b
        rw [hj,hk]
        simp [fixedAt]
      · exact m x e a b

include diag in
/-- Freeze all choices at once, without enumerating the product space.
No independence assertion is used for two occurrences of the same group. -/
theorem pairChoice (σ : V → U → B) (n : 0 < num U) :
    ∃ t : V → B, (∀ x, ∃ a, t x = σ x a) ∧
      num U * (num U * sum (fun x => sum (fun y => F x y (t x) (t y)))) ≤ score F σ := by
  obtain ⟨u₀,_⟩ := someP (P:=allV U) (by rw [allSize];exact n)
  obtain ⟨τ,s,sub,m⟩ := fixList F diag u₀ (Space.points (V:=V)) σ
  let t := fun x => τ x u₀
  refine ⟨t,fun x => sub x u₀,?_⟩
  have e : τ = (fun x _ => t x) := by
    funext x a
    exact m x (Space.complete x) a u₀
  rw [e] at s
  simpa only [score,const,mul] using s

end FixGraph.Front.Replacement

set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.fixAverage
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.pairChoice
