/- Derived from PairOffers.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760PairFlow
import LowTry1760PairQuote
import LowTry1760PlainOffers
noncomputable section
open Classical Private617
namespace FixGraph.Front.Inversion
open FixGraph.Front.Replacement
set_option maxHeartbeats 6200000
set_option maxRecDepth 62000

variable {V I₀ : Type} [Space V] [Space I₀] {G : Graph V}
variable {P L H W S T X O skip : V → Prop} {B : V → V → Prop}
variable {R U e eta high b a g Q cap total : Rat} {r : Int}
variable {M m π : V → Rat} {f : V × I₀ → V} {μ ν : V → Int} {ρ : Rat}
variable {E y d C Z extra : Rat}
variable (z : ReadyOffers G P L S T O W X skip B μ ν f M ρ R Q)
include z

variable {x : V} {J : V → Prop}
variable (h : Allocation G P L H W S B M r R U e eta high b a g Q cap total)
include h

theorem ReadyOffers.atPoint
    (n : 2 ≤ size H) (hx : H x)
    (bill : fullCross G P L S B M R ≤ C)
    (pd : 0 < d) (de : d ≤ E-e) (py : 0 < y)
    (short : ∀ i, T i → ¬S i → i=x → d ≤ m i)
    (long : ∀ i, T i → ¬S i → i≠x → E-e ≤ m i)
    {t : Rat} (pt : 0 < t) (ht : t ≤ 1)
    (ok : d ≤ t*(E-e))
    (pass :
      let w := t*(E-e)
      let j := min 1 (w/y)
      let Z := pairCeiling U e eta high (size H:Rat) b a g Q C
      pairTier U e eta high (size H:Rat) Q (min (a*Q) (cap*total)) a t j/w +
        Z*max 0 (1/y-1/w)+g*max 0 (d/sq y-sq j/w)+extra < d) :
    scaledTerms T S m d y (rawMatrix G P L B (rawSlots G P L O W X B f ρ)) + extra < d := by
  have l := z.flow h.basis.heavy
  have low (i : V) (ti : T i) (si : ¬S i) : d ≤ m i := by
    by_cases ix : i=x
    · exact short i ti si ix
    exact Rat.le_trans de (long i ti si ix)
  let j := min 1 (t*(E-e)/y)
  obtain ⟨y',hy,ne⟩ := heavyOther n hx
  let v := fun i => if i=x then (1:Rat) else t
  have vv (i : V) (_ : P i) : 0 ≤ v i ∧ v i ≤ 1 := by
    unfold v; split <;> grind
  have j' := specialMin (show 0 < t*(E-e) by grind) py (j:=j) rfl
  have jj := And.intro j'.1 j'.2.1
  obtain ⟨A,D,pr⟩ := h.reserve vv jj jj.1 (Or.inl rfl)
    hx hy ne (if_pos rfl) (t:=t) (u:=t) (q:=1) (if_neg (Ne.symm ne))
    (fun _ _ nx _ => if_neg nx) (by grind) (Rat.le_of_lt pt) ⟨Rat.le_of_lt pt,ht⟩
  obtain ⟨s,p⟩ := z.minToll h pd low bill
  exact pairPoint pr pd py pt ht de ok rfl short long
    l.positive (z.weighted vv jj) s p pass

theorem ReadyOffers.pairOffers
    (n : 2 ≤ size H) (bill : fullCross G P L S B M R ≤ C)
    (mix : LossMixture J d (E-e) m π)
    (joint : ∀ i j, J i → J j → i≠j → d+E ≤ m i+m j)
    (heavy : ∀ i, J i → H i)
    (orig : ∀ i, T i → ¬S i → J i)
    (py : 0 < y)
    (test : PairQuote U e eta high (size H:Rat) b a g Q cap total C d E y extra) :
    scaledTerms T S m d y (rawMatrix G P L B (rawSlots G P L O W X B f ρ)) + extra < d := by
  rcases test with test|⟨t,pt,ht,ok,pass⟩
  · have lo (i : V) (ti : T i) (si : ¬S i) := mix.minimum (orig i ti si)
    have pe : 0 < E := by
      have := mix.ord
      have := mix.positive
      have := Rat.le_trans h.basis.eps.1 h.basis.eps.2
      grind
    have l := z.flow h.basis.heavy
    obtain ⟨s,p⟩ := h.basis.duoFlow l mix.positive h.pair lo
    have k := directFlow mix.positive pe py lo
      (fun i j ti tj si sj => joint i j (orig i ti si) (orig j tj sj)) l.positive
      z.uniform (G:=G) (C:=C) bill s p
    exact (show ∀ A B r t : Rat, A ≤ B → B+r < t → A+r < t from
      fun _ _ _ _ a b => by grind) _ _ _ _ k test
  apply mix.corners py orig (fun _ _ => flowNN (z.flow h.basis.heavy).positive)
  intro x jx
  apply z.atPoint h n (heavy x jx) bill mix.positive mix.ord py _ _ pt ht ok pass
  · intro i _ _ ix
    rw [pairLow d (E-e) x i ix]
    exact Rat.le_refl
  intro i _ _ nx
  rw [pairHigh d (E-e) x i nx]
  exact Rat.le_refl

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.ReadyOffers.pairOffers
