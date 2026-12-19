/- Derived from SevenCaps.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760SevenCosts
noncomputable section
open Classical Private617
namespace FixGraph.Front.Inversion
open FixGraph.Front.Replacement
set_option maxHeartbeats 5800000
set_option maxRecDepth 62000

structure SevenCaps (s : Seven) (U e eta high K Q land a C W : Rat)
    (present : Bool) : Prop where
  total : s.weight 1 1 1 ≤ C
  light : s.light ≤ W
  none : present=false → s.light=0
  tier : ∀ t u q v j, 0 ≤ t → t ≤ 1 → 0 ≤ u → u ≤ 1 → t*q=u →
    0 < v → v+sq (1-u)+sq (1-q)=1 → 0 ≤ j → j ≤ 1 →
    s.weight t u j ≤ soloTier U e eta high K Q land a t u v j

variable {s : Seven} {U e eta high K Q land a C W : Rat} {present : Bool}
variable {E H EL HD d y t u w j q v extra : Rat}

theorem SevenCaps.direct (h : SevenCaps s U e eta high K Q land a C W present)
    (p : SevenRates E H EL HD d 1 1 w) (py : 0 < y) :
    s.cost E H EL HD d y ≤ (if present then (C-W)/w+W/min y w else C/w) := by
  obtain ⟨lo,hi,ls⟩ := p.light s
  have cap := Rat.le_trans hi ls
  have bound := Rat.le_trans (p.total s (j:=1) (by grind)) h.total
  rw [Rat.one_mul] at bound
  rw [s.separate E H EL HD d y p.pL p.pD py]
  cases present
  · rw [h.none rfl] at cap
    have z : s.tail EL HD d=0 := by grind
    rw [z,Rat.mul_zero,Rat.add_zero]
    change s.main E H EL HD d ≤ C/w
    apply canR p.pw
    rw [Rat.div_mul_cancel (by have := p.pw; grind)]
    grind
  exact directPrice p.pw py lo (Rat.le_trans cap h.light) bound

theorem SevenCaps.weighted (h : SevenCaps s U e eta high K Q land a C W present)
    (p : SevenRates E H EL HD d t u w) (py : 0 < y)
    (eq : t*q=u) (pv : 0 < v) (ev : v+sq (1-u)+sq (1-q)=1) :
    let j := if present then min 1 (w/y) else (0:Rat)
    let add := if present then W*max 0 (1/y-1/w) else (0:Rat)
    s.cost E H EL HD d y ≤ soloTier U e eta high K Q land a t u v j/w+add := by
  obtain ⟨lo,hi,ls⟩ := p.light s
  have cap := Rat.le_trans hi ls
  have f := h.tier t u q v
  have g (j : Rat) (pj : 0 ≤ j) (hj : j ≤ 1) :=
    Rat.le_trans (p.total s pj) (f j p.pt.1 p.pt.2 p.pu.1 p.pu.2 eq pv ev pj hj)
  rw [s.separate E H EL HD d y p.pL p.pD py]
  cases present
  · rw [h.none rfl] at cap
    have z : s.tail EL HD d=0 := by grind
    have b := g 0 Rat.le_refl (by grind)
    simp only [Rat.zero_mul,Rat.add_zero] at b
    change _ ≤ soloTier U e eta high K Q land a t u v 0/w+0
    rw [z,Rat.mul_zero,Rat.add_zero,Rat.add_zero]
    apply canR p.pw
    rw [Rat.div_mul_cancel (by have := p.pw; grind)]
    grind
  have c := specialMin p.pw py rfl
  exact singlePrice p.pw py rfl lo (Rat.le_trans cap h.light) (g _ c.1 c.2.1)

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.SevenCaps.direct
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.SevenCaps.weighted
