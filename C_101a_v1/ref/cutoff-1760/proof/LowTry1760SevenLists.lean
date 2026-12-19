/- Derived from SevenLists.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760SevenSources
noncomputable section
open Classical Private617
namespace FixGraph.Front.Inversion
open FixGraph.Front.Replacement
set_option maxHeartbeats 6000000
set_option maxRecDepth 62000

variable {V : Type} [Space V] {S T : V → Prop} {x l i j : V} {N : V → V → Rat}
variable {z E H HD L d y : Rat} {m a : V → Rat}

structure InitialLists (T S : V → Prop) (x l : V) (m a : V → Rat) (z E H L : Rat) : Prop where
  nn : ∀ i, T i → 0 ≤ a i
  small : ∀ i, T i → a i ≤ L
  sum : ∀ i j, T i → T j → i≠j → a i+a j ≤ L
  home : ∀ i, T i → ¬S i → i=x → z-a i ≤ m i
  rare : ∀ i, T i → ¬S i → i≠x → i=l → E-a i ≤ m i
  rest : ∀ i, T i → ¬S i → i≠x → i≠l → H-a i ≤ m i

omit [Space V] in
theorem ordinaryTag (si : ¬S i) (e : (tag S x l i)=.lamp) : False := by
  rw [tag,if_neg si] at e
  split at e <;> first | contradiction | (split at e <;> contradiction)

omit [Space V] in
theorem tagTerms (v : SevenRange z E H HD L d y)
    (a0 : InitialLists T S x l m a z E H L) (ti : T i) :
    0 < listFloor S m y i ∧
    (tag S x l i).width z E H y-a i ≤ listFloor S m y i ∧
    (tag S x l i=.lamp → listFloor S m y i=y) := by
  have pa := a0.nn i ti
  have sa := a0.small i ti
  by_cases si : S i
  · rw [listFloor,if_pos si,tag,if_pos si,OriginKind.width]
    exact ⟨v.py,by grind,fun _ => rfl⟩
  refine ⟨?_,?_,fun e => (ordinaryTag si e).elim⟩
  · rw [listFloor,if_neg si]
    obtain ⟨pd,_,eq,_,ez,he,_,_⟩ := v
    by_cases h : i=x
    · have := a0.home i ti si h
      grind
    by_cases k : i=l
    · have := a0.rare i ti si h k
      grind
    have := a0.rest i ti si h k
    grind
  rw [listFloor,if_neg si,tag,if_neg si]
  by_cases h : i=x
  · rw [if_pos h]
    exact a0.home i ti si h
  rw [if_neg h]
  by_cases k : i=l
  · rw [if_pos k]
    exact a0.rare i ti si h k
  rw [if_neg k]
  exact a0.rest i ti si h k

omit [Space V] in
theorem feePresent (ne : i≠j) (notBoth : S i → S j → False) :
    arcFare (tag S x l i) (tag S x l j) ≠ .skip := by
  unfold tag
  by_cases si : S i <;> by_cases sj : S j
  · exact (notBoth si sj).elim
  all_goals
    simp only [si,sj,if_true,if_false]
    repeat' split
    all_goals first | decide +kernel | grind

theorem priceTags (v : SevenRange z E H HD L d y)
    (a0 : InitialLists T S x l m a z E H L) (one : size S ≤ 1) (ti : T i) (tj : T j) :
    jointAt S m d y i j ≤ feeRate E H (E-L) HD d y (fee S x l i j) := by
  by_cases ne : i=j
  · subst j
    have c : jointAt S m d y i i=0 := by
      simp [jointAt,ordinaryAt,specialAt,pairAt,Rat.add_zero]
    rw [c,fee,if_pos rfl]
    exact Rat.le_refl
  have u (si : S i) (sj : S j) : False := by
    have := size2 si sj ne
    omega
  obtain ⟨p,lo,li⟩ := tagTerms v a0 ti
  obtain ⟨q,hi,lj⟩ := tagTerms v a0 tj
  apply canR (Rat.mul_pos p q)
  rw [jointExact ne p q d,fee,if_neg ne]
  exact applyPrice v _ _ (feePresent ne u) (a0.nn i ti) (a0.nn j tj)
    (a0.sum i j ti tj ne) lo hi li lj

theorem sevenBound (v : SevenRange z E H HD L d y)
    (a0 : InitialLists T S x l m a z E H L) (one : size S ≤ 1)
    (nn : ∀ i j, T i → T j → 0 ≤ N i j) :
    scaledTerms T S m d y N ≤ (summarySeven S T x l N nn).cost E H (E-L) HD d y := by
  dsimp only [Seven.cost,summarySeven]
  rw [←feeExpand]
  apply canR (show (0:Rat) < 2 by grind)
  rw [Rat.mul_comm (scaledTerms ..),expandTerms,tollAt,Rat.div_mul_cancel (by grind)]
  apply qMono
  intro i ti
  apply qMono
  intro j tj
  exact Rat.mul_le_mul_of_nonneg_right (priceTags v a0 one ti tj) (nn i j ti tj)

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.sevenBound
