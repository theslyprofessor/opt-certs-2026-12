/- Derived from AssignQuote.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760SevenQuote
noncomputable section
open Classical Private617
namespace FixGraph.Front.Inversion

def AssignQuote (U e eta high K Q land a C W d E y extra : Rat) : Prop :=
  let mid := (d+E)/2
  (C-W)/E+W/min y E+extra < d ∨
    (C-W)/mid+W/min y mid+extra < mid ∧
    ∃ t : Rat, 0 < t ∧ t ≤ 1 ∧
      let w := t*E
      let j := min 1 (w/y)
      d ≤ w ∧ ownTier U e eta high K Q land a t j/w + W*max 0 (1/y-1/w)+extra < d

end FixGraph.Front.Inversion
