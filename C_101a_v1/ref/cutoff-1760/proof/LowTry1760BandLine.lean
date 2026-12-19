/- Derived from BandLine.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760ListEnds
import LowNewArithmetic

noncomputable section
open Classical Private617
namespace FixGraph.Front.Inversion

/-- One point in a single bin. x,y are the smallest two missed lists
in row units divided by q−1. a=m/(2(q−1)). J is the normalized
expense from the pivot energy. -/
def lineCase (m peak cap p z z4 x y a J : Rat) : Prop :=
  let g2 := min peak (2*m)
  let t2 := 2-2*g2+sq g2/(2*m)
  let C1 := 1-5*m/4+sq (max 0 (3*m/2-peak))/(2*m)
  let c := 1-3*m/8+sq (max 0 (m-peak))/(3*m)
  let h3 := 3/2-9*m/16+sq (max 0 (5*m/4-peak))/(3*m)
  (a=m/2 ∧ x*y ≤ sq p ∧ y ≤ cap ∧ C1-x ≤ J ∧ t2-x-y ≤ J) ∨
  (a=m/4 ∧ x*y ≤ sq z ∧ c-x ≤ J ∧ h3-x-y ≤ J) ∨
  (a ≤ m/6 ∧ x ≤ z4 ∧ 1-z4-7*m/36 ≤ J)

/-- Interface to the scalar dual-price envelope. -/
def lineRule (m peak cap p z z4 L M : Rat) : Prop :=
  ∀ x y a J : Rat, 0 ≤ x → x ≤ y → x ≤ p → a ≤ m/2 →
    lineCase m peak cap p z z4 x y a J → x+a-L*J ≤ M

end FixGraph.Front.Inversion

namespace FixGraph.Front.Inversion

def lineInc (b peak D e n q : Rat) :=
  min b (peak*D+sq D/2+e*(q*n+sq n/2))

/-- This is exactly the three starBand radicands in the cl branch. -/
structure Radius (b peak D e n p z z4 : Rat) : Prop where
  nb : 0 ≤ b
  ng : 0 ≤ peak
  nd : 0 ≤ D
  ne : 0 ≤ e
  nn : 0 ≤ n
  np : 0 ≤ p
  nz : 0 ≤ z
  nz4 : 0 ≤ z4
  hp : e + sq peak/4 + lineInc b peak D e n 2 ≤ sq p
  hz : sq peak/12 + 3*e/4 + lineInc b peak D e n 3/4 ≤ sq z
  hz4 : sq peak/24 + 2*e/3 + lineInc b peak D e n 4/9 ≤ sq z4

end FixGraph.Front.Inversion
