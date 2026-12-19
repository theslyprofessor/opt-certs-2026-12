/- Derived from SpecialPrice.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760SpecialCount
noncomputable section
open Classical Private617
namespace FixGraph.Front.Inversion
open FixGraph.Front.Replacement (canR qSquare maxBoth)
set_option maxHeartbeats 5500000

variable {w f j A C G W g d T : Rat}

theorem specialMin (pw : 0 < w) (pf : 0 < f) (eq : j=min 1 (w/f)) :
    0 ≤ j ∧ j ≤ 1 ∧ 1/f ≤ j/w + max 0 (1/f-1/w) := by
  have a : 0 < w/f := by rw [Rat.div_def]; exact Rat.mul_pos pw (Rat.inv_pos.mpr pf)
  have b := maxBoth 0 (1/f-1/w)
  change j=(if 1≤w/f then 1 else w/f) at eq
  split at eq
  · rw [eq]; grind
  · have e : 1/f = j/w := by
      apply Rat.le_antisymm
      · apply canR pw
        rw [Rat.div_mul_cancel (by grind),eq]
        rw [Rat.div_def, Rat.div_def]
        grind
      · apply canR pw
        rw [Rat.div_mul_cancel (by grind),eq]
        rw [Rat.div_def, Rat.div_def]
        grind
    exact ⟨by grind,by grind,by grind⟩

/-- A is the entire scaled cost for two ordinary origins. C is the
heavy-thinned numerator for one exceptional clique against a heavy
origin. G is the special-pair numerator. Only these last two can need
a correction beyond the weighted price. -/
theorem specialPrice (pw : 0 < w) (pf : 0 < f) (eq : j=min 1 (w/f))
    (pc : 0 ≤ C) (uc : C ≤ W) (pg : 0 ≤ G) (ug : G ≤ g)
    (charge : w*A+j*C+sq j*G ≤ T) (d : Rat) :
    A + (1/f)*C + (d/sq f)*G ≤
      T/w + W*max 0 (1/f-1/w) + g*max 0 (d/sq f-sq j/w) := by
  have u := (specialMin pw pf eq).2.2
  have v := maxBoth 0 (d/sq f-sq j/w)
  have m := Rat.mul_le_mul_of_nonneg_right u pc
  have n := Rat.mul_le_mul_of_nonneg_right
    (show d/sq f ≤ sq j/w + max 0 (d/sq f-sq j/w) by grind) pg
  have b := Rat.mul_le_mul_of_nonneg_right uc (maxBoth 0 (1/f-1/w)).1
  have c := Rat.mul_le_mul_of_nonneg_right ug v.1
  have le : A+j/w*C+sq j/w*G ≤ T/w := by
    apply canR pw
    rw [Rat.div_mul_cancel (by grind)]
    have e := congrArg (fun t => C*t) (show j/w*w=j from Rat.div_mul_cancel (by grind))
    have h := congrArg (fun t => G*t) (show sq j/w*w=sq j from Rat.div_mul_cancel (by grind))
    grind
  grind

theorem singlePrice (pw : 0 < w) (pf : 0 < f) (eq : j=min 1 (w/f))
    (pc : 0 ≤ C) (uc : C ≤ W) (charge : w*A+j*C ≤ T) :
    A+(1/f)*C ≤ T/w+W*max 0 (1/f-1/w) := by
  have ss := specialPrice pw pf eq pc uc (G:=0) (g:=0) (by grind) (by grind)
    (A:=A) (T:=T) (by grind) 0
  grind

/-- Unweighted alternative, with the exact min needed to avoid
discounting a special contribution just because f is large. -/
theorem directPrice (pw : 0 < w) (pf : 0 < f)
    (pc : 0 ≤ C) (uc : C ≤ W) (charge : w*A+C ≤ T) :
    A+(1/f)*C ≤ (T-W)/w+W/min f w := by
  have lo : 0 < min f w := by
    change 0 < if f≤w then f else w
    split <;> assumption
  have mi := FixGraph.Front.Replacement.minCaps f w
  have e : (1/f)*f=1 := Rat.div_mul_cancel (by grind)
  have h : 0 ≤ 1/f := by rw [Rat.div_def]; exact Rat.mul_nonneg (by grind) (Rat.le_of_lt (Rat.inv_pos.mpr pf))
  have c : (1/f)*(min f w) ≤ 1 := by
    have p := Rat.mul_le_mul_of_nonneg_left mi.1 h
    grind
  have hl : (1/f)*C ≤ C/min f w := by
    apply canR lo
    rw [Rat.div_mul_cancel (by grind)]
    have p := Rat.mul_le_mul_of_nonneg_right c pc
    grind
  have hR : (W/min f w-C/min f w)*w ≥ W-C := by
    have q₁ : W/min f w*min f w=W := Rat.div_mul_cancel (by grind)
    have q₂ : C/min f w*min f w=C := Rat.div_mul_cancel (by grind)
    have cc : C/min f w ≤ W/min f w := canR lo (by rw [q₁,q₂]; exact uc)
    have p := Rat.mul_le_mul_of_nonneg_left mi.2 (show 0 ≤ W/min f w-C/min f w by grind)
    grind
  have rc := Rat.mul_le_mul_of_nonneg_right hl (Rat.le_of_lt pw)
  apply canR pw
  have q₃ : (T-W)/w*w=T-W := Rat.div_mul_cancel (by grind)
  grind

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.specialPrice
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.directPrice
