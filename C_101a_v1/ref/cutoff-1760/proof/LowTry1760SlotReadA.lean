/- Derived from SlotReadA.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760SlotSingle
noncomputable section
open Classical Private617
namespace FixGraph.Front.Extension
open Replacement Inversion
set_option maxHeartbeats 6400000
set_option maxRecDepth 65000

/-- The assigned endpoint in the same parenthesization as fixed. -/
def readAssigned (v : Row) (e eta K U x A C W Q B D z : Rat) :=
  let y := z-v.a*factorL v
  let full := B-v.s
  let shortE := min full (1-z-e-(U+eta)/(2*z-e))
  let d := min (shortE+eta) (1-z-e-U/(2*z-e))-D
  let mid := (d+full)/2
  let land := min (v.a*Q) ((load v e 1 v.p1).cap*A)
  let quick := decide ((C-W)/full+W/min y full < d) ||
    (decide ((C-W)/mid+W/min y mid < mid) &&
      oneGrid.any (fun i =>
        let t := i/20
        let w := t*full
        let j := min 1 (w/y)
        decide (w ≥ d ∧ ownTier U e eta x K Q land v.a t j/w+W*max 0 (1/y-1/w) < d)))
  decide (D < B-z ∧ 0 < y ∧ 0 < d ∧ d ≤ full ∧
      (C-W)/full+W/min y full+remnant v e 1 v.p1 z < full-D+eta) && quick

variable {v : Row} {B u K z : Rat}

def readAt (v : Row) (B u K z : Rat) :=
  readAssigned v (1/1760) (margin v B u K) K (Replacement.budget v B u K)
    (lastX v B u K) (room v B u K) (singleC v B u K) (singleW v B u K)
    (singleQ v B u K) (baseMass v B u K) (singleCost v B u K) z

theorem readAtSound (h : readAt v B u K z = true) : assignedTests v B u K z := by
  let U := Replacement.budget v B u K
  let η := margin v B u K
  have eq : 1-v.s-1/1760-(U+η)/(2*v.s-1/1760)=baseMass v B u K-v.s := by
    change 1-v.s-1/1760-(U+η)/(2*v.s-1/1760)=1-((U+η)/(2*v.s-1/1760)+1/1760)-v.s
    grind
  simp only [readAt,readAssigned,Bool.and_eq_true,Bool.or_eq_true,
    List.any_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨_,py,pd,order,last⟩,test⟩ := h
  dsimp only [assignedTests,lowPrice]
  unfold U η at eq
  rw [eq]
  refine ⟨py,pd,order,?_,?_⟩
  · rcases test with a|⟨mid,i,m,t,g⟩
    · left
      rw [Rat.add_zero]
      exact a
    have bounds := oneRange m
    right
    refine ⟨?_,i/20,bounds.1,Rat.le_of_lt bounds.2,t,?_⟩
    · rw [Rat.add_zero]
      exact mid
    rw [Rat.add_zero]
    exact g
  left
  rw [show baseMass v B u K-v.s+margin v B u K-singleCost v B u K=
      baseMass v B u K-v.s-singleCost v B u K+margin v B u K by grind]
  exact last

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.readAtSound
