import RankOwners
open Private617.Rank
namespace FixGraph.Front.Route
set_option maxHeartbeats 3600000

structure Rate (u ε Q W K : Rat) : Prop where
  un : 0 ≤ u
  kn : 0 ≤ K
  square : ε ≤ u*u
  top : Q+ε ≤ u*(1-u)
  wn : 0 ≤ W
  wide : Q+ε ≤ W*W
  small : 3*W ≤ 1
  first : let H := (u+2*W)/3
          (W-u)*(W-u)*(W+H) ≤ 4*K*Q*(1-2*H)
  last : 2*(W-u)*(W-u)*(W+W) ≤ 9*K*Q*(1-2*W)

theorem Rate.applies {u ε Q W K p x y c : Rat} (h : Rate u ε Q W K)
    (cap : p ≤ Q) (hot : u < x) (ch : x ≤ y)
    (lo : x*y ≤ c) (hi : c ≤ p+ε) :
    3*x ≤ 1 ∧ (x-u)*(p+ε-x*x) ≤ p*K*(1-2*x) := by
  have pp := (highPositive h.un hot ch h.square lo hi).1
  have pos : 0 < Q := by grind
  have px : 0 ≤ x := Rat.le_trans h.un (Rat.le_of_lt hot)
  have z := Rat.mul_le_mul_of_nonneg_left ch px
  have w : x ≤ W := by
    have q := h.wide
    have t := h.wn
    apply Classical.byContradiction
    intro no
    have := Rat.mul_pos (show 0 < x-W by grind) (show 0 < x+W by grind)
    grind
  have f := h.small
  have lo2 := Rat.mul_nonneg (show 0 ≤ x-u by grind) (show 0 ≤ x+u by have := h.un;grind)
  have eu := h.square
  refine ⟨by grind,rateTransfer (Rat.le_of_lt pp) (Rat.le_of_lt hot) cap pos (by grind) h.wide ?_⟩
  by_cases d : 3*x ≤ u+2*W
  · apply rateEnvelope (H:=(u+2*W)/3) (a:=4) (b:=1) (by decide) (by decide)
      (Rat.le_of_lt pos) h.kn px (by grind) w
    · have := rateQuarter u x W
      grind
    · have t := h.first
      dsimp only at t
      grind
  · exact rateEnvelope (H:=W) (a:=9) (b:=2) (by decide) (by decide)
      (Rat.le_of_lt pos) h.kn px w w (rateNinth (by grind) w) h.last

end FixGraph.Front.Route
set_option pp.fullNames true in
#print axioms FixGraph.Front.Route.Rate.applies
