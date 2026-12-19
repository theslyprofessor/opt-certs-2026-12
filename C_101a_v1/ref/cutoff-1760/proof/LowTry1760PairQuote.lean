/- Derived from PairQuote.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760TouchReady
import LowTry1760TierSchedules
noncomputable section
open Classical Private617
namespace FixGraph.Front.Inversion

def pairCeiling (U e eta high K b a g Q C : Rat) :=
  min C (twoTouch b high eta a e K U g+2*g*Q)

def PairQuote (U e eta high K b a g Q cap total C d E y extra : Rat) : Prop :=
  let Z := pairCeiling U e eta high K b a g Q C
  (C-Z)/E+Z/min y E+d*g/sq y+extra < d ∨
  ∃ t : Rat, 0 < t ∧ t ≤ 1 ∧
    let w := t*(E-e)
    let j := min 1 (w/y)
    d ≤ w ∧
    pairTier U e eta high K Q (min (a*Q) (cap*total)) a t j/w +
      Z*max 0 (1/y-1/w)+g*max 0 (d/sq y-sq j/w)+extra < d

end FixGraph.Front.Inversion
