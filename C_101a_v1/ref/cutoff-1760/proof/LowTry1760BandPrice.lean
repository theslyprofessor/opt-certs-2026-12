/- Derived from BandPrice.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760BandScalar
import LowTry1760ScaleFee
noncomputable section
open Classical Private617
namespace FixGraph.Front.Replacement
set_option maxHeartbeats 3800000
set_option maxRecDepth 60000

variable {x K count width e eta k J F L bound idx z δ μ : Rat}
variable {root triple quad : Nat}

def bandRate (cl : Bool) (e eta k J F L bound idx : Rat) (root triple quad : Nat) :=
  let a := bound*idx/16
  let b := bound*(idx+1)/16
  let H := rootVal root
  let A := k*bandLag J F L a
  let peak := A+eta+b/(1-e)
  let cap := 1+b/(1-e)
  let w0 := k*(H+A/2)
  if cl then better w0 k H A cap peak (rootVal triple) (rootVal quad) else w0

theorem simpleOutput (p : 2 < L) (lo : bound*idx/16 ≤ z) (hi : z ≤ bound*(idx+1)/16)
    (j : δ+2*z ≤ J) (f : δ+2*(L-1)*z ≤ F)
    (pw : 0 ≤ bandRate false e eta k J F L bound idx root triple quad)
    (pay : μ ≤ z+bandRate false e eta k J F L bound idx root triple quad*δ) :
    μ ≤ (starBand false x K count width e eta k J F L bound idx root triple quad).2 :=
  bandSimple p lo hi j f pw pay

theorem cloneOutput (p : 2 < L) (lo : bound*idx/16 ≤ z) (hi : z ≤ bound*(idx+1)/16)
    (j : δ+2*z ≤ J) (f : δ+2*(L-1)*z ≤ F)
    (pw : 0 ≤ bandRate true e eta k J F L bound idx root triple quad)
    (pay : μ ≤ z+bandRate true e eta k J F L bound idx root triple quad*δ)
    (bill : let t := min 1 (count/K)
            let w := bandRate true e eta k J F L bound idx root triple quad
            μ ≤ feeNumer t x eta width count K e/(2*t*(L-1)) + (L*w/(L-1))*δ) :
    μ ≤ (starBand true x K count width e eta k J F L bound idx root triple quad).2 := by
  let w := bandRate true e eta k J F L bound idx root triple quad
  let t := min 1 (count/K)
  have ps : 0 ≤ L*w/(L-1) := by
    have lp : 0<L-1 := by grind
    apply canR lp
    rw [Rat.zero_mul,Rat.div_mul_cancel (by grind)]
    exact Rat.mul_nonneg (by grind) pw
  exact bandClones (fee:=feeNumer t x eta width count K e/(2*t*(L-1))) p lo hi j f
    pw ps pay bill

end FixGraph.Front.Replacement
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.simpleOutput
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.cloneOutput
