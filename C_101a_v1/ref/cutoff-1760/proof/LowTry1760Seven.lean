/- Derived from Seven.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760TierSchedules
noncomputable section
open Classical Private617
namespace FixGraph.Front.Inversion

/-- Seven disjoint types of unordered conflicts.
A B C F correspond to the ordinary pairs xy, xo, yo, oo.
X Y Z correspond to a special against x,y,o. -/
structure Seven where
  A : Rat
  B : Rat
  C : Rat
  F : Rat
  X : Rat
  Y : Rat
  Z : Rat
  pa : 0 ≤ A
  pb : 0 ≤ B
  pc : 0 ≤ C
  pf : 0 ≤ F
  px : 0 ≤ X
  py : 0 ≤ Y
  pz : 0 ≤ Z

def Seven.cost (s : Seven) (E H EL HD d y : Rat) :=
  s.A*(1/E)+s.B*(1/H)+s.C*(d/(EL*H))+s.F*(d/(HD*H))+
    s.X*(1/y)+s.Y*(d/(EL*y))+s.Z*(d/(HD*y))

def Seven.weight (s : Seven) (t u j : Rat) :=
  s.A*t+s.B*u+s.C*(t*u)+s.F*(u*u)+s.X*j+s.Y*(t*j)+s.Z*(u*j)

def Seven.light (s : Seven) := s.X+s.Y+s.Z

end FixGraph.Front.Inversion
