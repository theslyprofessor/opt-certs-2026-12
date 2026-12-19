/- Derived from BlockedRate.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760DebitLaw

/-! Common target for the short and long cases of blocked prefixes. -/
noncomputable section
open Classical Private617
namespace FixGraph.Front.Extension

def blockedLoss (v : Row) (e j p d m D : Rat) : Rat :=
  min m (d*(load v e j p).off-D)

structure BlockedRate (v : Row) (e j p b d m D h Y : Rat) : Prop where
  abs : h ≤ blockedLoss v e j p d m D + Y*(load v e j p).cap
  unit : h ≤ blockedLoss v e j p d m D + Y*((load v e j p).c*(d+m))
  affine : h ≤ blockedLoss v e j p d m D + Y*((load v e j p).base*m+(load v e j p).perA*d)
  disc : b < v.l → h ≤ blockedLoss v e j p d m D + Y*capAt v e j p b

end FixGraph.Front.Extension
