import OneThird.Sec4
import OneThird.Sec4b
import OneThird.Sec2b
import OneThird.Sec5

/-!
# The main theorem: every finite non-chain poset has an incomparable pair `a, b` with
`6141/20000 < Pr(a ◁ b) < 13859/20000`.
-/

open Finset

namespace OneThird

open scoped Classical

variable {α : Type} [DecidableEq α]

namespace FP

variable (P : FP α)

variable {P}

theorem sec45 {I : Inputs} {L : P.Lab} (hS : P.S45 I L) : False := by
  have h2 := hS.TL_card
  have hne : (P.TL L).Nonempty := Finset.card_pos.1 (by omega)
  set j := (P.TL L).min' hne with hjdef
  have hj : j ∈ P.TL L := Finset.min'_mem _ hne
  have hne1 : ((P.TL L).erase j).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hj]; omega
  set k := ((P.TL L).erase j).min' hne1 with hkdef
  have hk' : k ∈ (P.TL L).erase j := Finset.min'_mem _ hne1
  have hk : k ∈ P.TL L := Finset.mem_of_mem_erase hk'
  have hjk : j < k := Finset.min'_lt_of_mem_erase_min' _ hne hk'
  by_cases hc : (P.TL L).card = 2
  · have hT : P.TL L = {j, k} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact hj
        · exact hk
      · rw [hc, Finset.card_pair (ne_of_lt hjk)]
    exact sec4_two hS hjk hT
  · have hne2 : (((P.TL L).erase j).erase k).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hk', Finset.card_erase_of_mem hj]; omega
    set l := (((P.TL L).erase j).erase k).min' hne2 with hldef
    have hl' : l ∈ ((P.TL L).erase j).erase k := Finset.min'_mem _ hne2
    have hl : l ∈ P.TL L := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hl')
    have hkl : k < l := Finset.min'_lt_of_mem_erase_min' _ hne1 hl'
    have hfirst : ∀ i ∈ P.TL L, i < l → i = j ∨ i = k := by
      intro i hi hil
      by_contra h
      push_neg at h
      have hi' : i ∈ ((P.TL L).erase j).erase k := by
        simp only [Finset.mem_erase]
        exact ⟨h.2, h.1, hi⟩
      have := Finset.min'_le _ i hi'
      rw [← hldef] at this
      omega
    have hj3 := (hS.TL_ge3 hj).1
    rcases (show l = 5 ∨ 6 ≤ l by omega) with h5 | h6
    · exact sec4_three_l5 hS hj hk hl hjk hkl hfirst h5
    · exact sec5 hS hj hk hl hjk hkl hfirst h6

variable (P)

/-- Every element lies above (or is) a minimal element. -/
theorem exists_min_le {z : α} (hz : z ∈ P.S) : ∃ m, P.IsMin m ∧ (m = z ∨ P.lt m z) := by
  obtain ⟨m, hm, hmin⟩ := (P.S.filter (fun y => y = z ∨ P.lt y z)).exists_min_image
    (fun y => (P.S.filter (fun w => P.lt w y)).card) ⟨z, by simp [hz]⟩
  simp only [Finset.mem_filter] at hm hmin
  refine ⟨m, ⟨hm.1, ?_⟩, hm.2⟩
  intro w hw hwm
  have hwz : w = z ∨ P.lt w z := by
    rcases hm.2 with h | h
    · subst h; exact Or.inr hwm
    · exact Or.inr (P.trans hwm h)
  have h1 := hmin w ⟨hw, hwz⟩
  have hsub : P.S.filter (fun y => P.lt y w) ⊂ P.S.filter (fun y => P.lt y m) := by
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨w, by simp [hw, hwm], by simp [P.irrefl]⟩
    · intro y hy
      simp only [Finset.mem_filter] at hy ⊢
      exact ⟨hy.1, P.trans hy.2 hwm⟩
  have h2 := Finset.card_lt_card hsub
  omega

/-- Under `HQ` a poset cannot have two minimal elements. -/
theorem core (I : Inputs) (hHQ : P.HQ) (hmin : ∃ a b, a ≠ b ∧ P.IsMin a ∧ P.IsMin b) : False := by
  have hne : P.S.Nonempty := by
    obtain ⟨a0, -, -, ha0, -⟩ := hmin
    exact ⟨a0, ha0.1⟩
  obtain ⟨L⟩ := FP.Lab.exists_of P I hHQ hne
  have h11 : ∀ i, 1 ≤ i → i ≤ P.S.card → |L.H i - i| < 782/1000 :=
    fun i h1 h2 => P.displacement I hHQ L h1 h2
  obtain ⟨hn, hm⟩ := P.sec3 I hHQ L h11 hmin
  exact sec45 (I := I) (L := L) ⟨hHQ, hn, h11, hm⟩

end FP

/-- Main theorem, for finite strict posets given as `FP`. -/
theorem main_FP (I : Inputs) {α : Type} [DecidableEq α] (P : FP α) (hP : ∃ a b, P.Incomp a b) :
    ∃ a b, P.Incomp a b ∧ (6141/20000 : ℝ) < P.prec a b ∧ P.prec a b < 13859/20000 := by
  induction hn : P.S.card using Nat.strong_induction_on generalizing P with
  | _ n ih =>
  by_contra hcon
  have hcon' : ∀ a b, P.Incomp a b → (6141/20000 : ℝ) < P.prec a b → 13859/20000 ≤ P.prec a b := by
    intro a b hab h1
    by_contra h2
    exact hcon ⟨a, b, hab, h1, lt_of_not_ge h2⟩
  have hHQ : P.HQ := by
    intro a ha b hb hab
    by_cases h1 : P.lt a b
    · right
      rw [P.prec_eq_zero_of_lt hb ha h1]
      norm_num
    · by_cases h2 : P.lt b a
      · left
        rw [P.prec_eq_zero_of_lt ha hb h2]
        norm_num
      · have hinc : P.Incomp a b := ⟨ha, hb, hab, h1, h2⟩
        by_cases h3 : P.prec a b ≤ 6141/20000
        · left; linarith
        · have h4 := hcon' a b hinc (by linarith)
          have h5 := P.prec_add_prec ha hb hab
          right; linarith
  by_cases hmin : ∃ a b, a ≠ b ∧ P.IsMin a ∧ P.IsMin b
  · exact P.core I hHQ hmin
  · push_neg at hmin
    obtain ⟨a, b, hinc⟩ := hP
    obtain ⟨m, hm, -⟩ := P.exists_min_le hinc.1
    have huniq : ∀ z ∈ P.S, z ≠ m → P.lt m z := by
      intro z hz hzm
      obtain ⟨m', hm', hm'z⟩ := P.exists_min_le hz
      have : m' = m := by
        by_contra hne
        exact hmin m' m hne hm' hm
      subst this
      rcases hm'z with h | h
      · exact absurd h.symm hzm
      · exact h
    have ham : a ≠ m := by
      intro h; subst h
      exact hinc.2.2.2.1 (huniq b hinc.2.1 (Ne.symm hinc.2.2.1))
    have hbm : b ≠ m := by
      intro h; subst h
      exact hinc.2.2.2.2 (huniq a hinc.1 hinc.2.2.1)
    set P' := P.restrict (P.S.erase m) with hP'
    have hcard : P'.S.card < n := by
      rw [← hn]
      exact Finset.card_erase_lt_of_mem hm.1
    have hinc' : P'.Incomp a b :=
      ⟨Finset.mem_erase.2 ⟨ham, hinc.1⟩, Finset.mem_erase.2 ⟨hbm, hinc.2.1⟩, hinc.2.2.1,
        hinc.2.2.2.1, hinc.2.2.2.2⟩
    obtain ⟨c, d, hcd, h1, h2⟩ := ih _ hcard P' ⟨a, b, hinc'⟩ rfl
    have heq := P.prec_erase_unique_min hm.1 huniq hcd.1 hcd.2.1
    have hcdP : P.Incomp c d :=
      ⟨Finset.mem_of_mem_erase hcd.1, Finset.mem_of_mem_erase hcd.2.1, hcd.2.2.1,
        hcd.2.2.2.1, hcd.2.2.2.2⟩
    rw [heq] at h1 h2
    exact hcon ⟨c, d, hcdP, h1, h2⟩

/-- Main theorem, for a finite partial order. -/
theorem main (I : Inputs) {β : Type} [PartialOrder β] [Fintype β] [DecidableEq β]
    (h : ∃ a b : β, ¬ a ≤ b ∧ ¬ b ≤ a) :
    ∃ a b : β, ¬ a ≤ b ∧ ¬ b ≤ a ∧
      (6141/20000 : ℝ) < (ofPO β).prec a b ∧ (ofPO β).prec a b < 13859/20000 := by
  have hP : ∃ a b, (ofPO β).Incomp a b := by
    obtain ⟨a, b, h1, h2⟩ := h
    refine ⟨a, b, Finset.mem_univ _, Finset.mem_univ _, ?_, ?_, ?_⟩
    · rintro rfl; exact h1 le_rfl
    · exact fun h' => h1 (le_of_lt h')
    · exact fun h' => h2 (le_of_lt h')
  obtain ⟨a, b, hab, h1, h2⟩ := main_FP I (ofPO β) hP
  refine ⟨a, b, ?_, ?_, h1, h2⟩
  · intro h'
    rcases lt_or_eq_of_le h' with h'' | h''
    · exact hab.2.2.2.1 h''
    · exact hab.2.2.1 h''
  · intro h'
    rcases lt_or_eq_of_le h' with h'' | h''
    · exact hab.2.2.2.2 h''
    · exact hab.2.2.1 h''.symm

end OneThird
