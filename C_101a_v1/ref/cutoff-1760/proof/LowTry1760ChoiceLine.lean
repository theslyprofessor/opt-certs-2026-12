/- Derived from ChoiceLine.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760LineEnds
noncomputable section
open Classical Private617
namespace FixGraph.Front.Inversion
open FixGraph.Front.Replacement
set_option maxHeartbeats 3800000
set_option maxRecDepth 24000

def upperLine (R : List (Rat × Rat)) (h j L : Rat) : Rat :=
  R.foldl (fun z y => max z (y.1-L*y.2)) (h-L*j)

def payLine (R : List (Rat × Rat)) (k h j w : Rat) (v : Rat × Rat) : Rat :=
  if h > v.1 ∧ j > v.2 then
    let L := (h-v.1)/(j-v.2)
    min w (L+k*upperLine R h j L)
  else w

theorem upperFold (R : List (Rat × Rat)) (L b : Rat) :
    let m := R.foldl (fun z y => max z (y.1-L*y.2)) b
    b ≤ m ∧ ∀ v ∈ R, v.1-L*v.2 ≤ m := by
  induction R generalizing b with
  | nil => exact ⟨Rat.le_refl,by simp⟩
  | cons x R ih =>
    obtain ⟨b₁,b₂⟩ := maxBoth b (x.1-L*x.2)
    obtain ⟨hi,all⟩ := ih (max b (x.1-L*x.2))
    refine ⟨Rat.le_trans b₁ hi,?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with h|h
    · subst v;exact Rat.le_trans b₂ hi
    exact all _ h

theorem lowerFold (R T : List (Rat × Rat)) (h j k w : Rat) :
    let cost := T.foldl (payLine R k h j) w
    w ≤ cost ∨ ∃ L, 0 ≤ L ∧ L+k*upperLine R h j L ≤ cost := by
  induction T generalizing w with
  | nil => exact Or.inl (Rat.le_refl)
  | cons v T ih =>
    dsimp only [List.foldl_cons]
    have alt := ih (payLine R k h j w v)
    rcases alt with low | high
    · by_cases move : h > v.1 ∧ j > v.2
      · let L := (h-v.1)/(j-v.2)
        have pl : 0 ≤ L := fracNN (by grind) (by grind)
        have val : payLine R k h j w v = min w (L+k*upperLine R h j L) := if_pos move
        by_cases q : w ≤ L+k*upperLine R h j L
        · left
          apply Rat.le_trans _ low
          rw [val]
          exact leMinCaps (Rat.le_refl) q
        · right
          refine ⟨L,pl,Rat.le_trans ?_ low⟩
          rw [val]
          exact leMinCaps (by grind) (Rat.le_refl)
      · left
        apply Rat.le_trans _ low
        rw [show payLine R k h j w v = w from if_neg move]
        exact Rat.le_refl
    exact Or.inr high

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.lowerFold
