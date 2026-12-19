/- Derived from AssignedMinimum.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760AssignedInterpolation

/-! Shift the scale up to the actual shortest list, capped at the
    midpoint. The opposite floor uses the same combined list mass. -/
noncomputable section
open Classical Private617 FixGraph.Front.Inversion FixGraph.Front.Replacement
namespace FixGraph.Front.Extension
set_option maxHeartbeats 4400000

variable {s : Seven} {E d y u m x a b : Rat}

theorem shortestFloors (hd : 0 < d) (de : d ≤ E) (low : d ≤ m) :
    let a := min m ((d+E)/2)
    let b := d+E-a
    0 < a ∧ a ≤ b ∧ a ≤ m ∧ ∀ x : Rat, m ≤ x → d+E ≤ m+x → b ≤ x := by
  intro a b
  have u : d ≤ a := leMinCaps low (by grind)
  have p : a ≤ m ∧ a ≤ (d+E)/2 := minCaps _ _
  unfold b
  refine ⟨by grind,by grind,p.1,?_⟩
  intro x mx sum
  unfold a
  rw [Rat.min_def]
  split <;> grind

theorem AssignedPass.minimum (p : AssignedPass s E d y u) (low : d ≤ m) :
    let a := min m ((d+E)/2)
    let b := d+E-a
    clears s b b b b a y u := by
  intro a b
  let h := (d+E)/2
  have de := p.high
  have pd := p.pos
  have up : d ≤ h := by unfold h; grind
  have ha : h ≤ E := by unfold h; grind
  have eq : h+h=d+E := by unfold h; grind
  have ax : d ≤ a := leMinCaps low up
  have ay : a ≤ h := (minCaps _ _).2
  by_cases fixed : d=h
  · have one : a=d := by grind
    have two : b=E := by unfold b; grind
    rw [two,one]
    exact p.first
  obtain ⟨k,lo,hi,atK⟩ := qInterp (show d < h by grind) ax ay
  have shift : mix k E h=b := by
    have aux := congrArg (fun z => z*k) eq
    unfold b mix
    unfold mix at atK
    grind
  have r : Along k a d h := ⟨by grind,by grind,up,by grind⟩
  have f : Falling k b E h := ⟨by grind,ha,by grind⟩
  exact sevenChord lo hi f f f f r (by grind) (fallStay _ p.spec) (leFlat _ u) p.first p.mid

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.AssignedPass.minimum
