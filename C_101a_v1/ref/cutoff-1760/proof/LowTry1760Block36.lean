/- Derived from Block0.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760Plan
namespace Proof1760
open Private617
set_option maxRecDepth 60000
set_option maxHeartbeats 320000000
theorem group36 : scheduleOK 1760 13 input36 p255 0 0 g36 = true := by decide +kernel
#print axioms group36
end Proof1760
