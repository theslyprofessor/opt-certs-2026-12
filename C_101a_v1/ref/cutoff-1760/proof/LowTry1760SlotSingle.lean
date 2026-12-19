/- Derived from SlotSingle.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760SlotAllocation
import LowTry1760WholeCharge
import LowTry1760AssignQuote
import LowTry1760HeavyRead
noncomputable section
open Classical Private617
namespace FixGraph.Front.Extension
open Replacement Inversion
set_option maxHeartbeats 6200000
set_option maxRecDepth 64000

def singleQ (v : Row) (B u K : Rat) := serviceBudget v B u K 1 v.p1

def singleLand (v : Row) (B u K : Rat) :=
  min (v.a*singleQ v B u K) ((load v (1/1760) 1 v.p1).cap*room v B u K)

def singleW (v : Row) (B u K : Rat) :=
  oneTouch (touchBeta v B u K) (lastX v B u K) (margin v B u K) v.a (1/1760)
    K (Replacement.budget v B u K) + (sq v.a+1/1760)*singleQ v B u K

def singleC (v : Row) (B u K : Rat) :=
  let e := (1:Rat)/1760
  let τ := load v e 1 v.p1
  max (singleW v B u K) (fullCharge (Replacement.budget v B u K) v.a K
    (lastX v B u K) e 1 (margin v B u K) (singleQ v B u K) τ.cap (room v B u K) τ.c u)

def singleHi (v : Row) (B u K : Rat) := 1+Replacement.budget v B u K/(1-1/1760)

def assignedTests (v : Row) (B u K z : Rat) :=
  let e := (1:Rat)/1760
  let U := Replacement.budget v B u K
  let η := margin v B u K
  let D := singleCost v B u K
  let E := baseMass v B u K-v.s
  let d := lowPrice v.s e η U D z
  let y := z-v.a*factorL v
  let test := AssignQuote U e η (lastX v B u K) K (singleQ v B u K)
    (singleLand v B u K) v.a (singleC v B u K) (singleW v B u K)
  0 < y ∧ 0 < d ∧ d ≤ E ∧ test d E y 0 ∧
    test (E+η-D) E y (remnant v e 1 v.p1 z)

def mainHeavy (v : Row) (B u K z E pay : Rat) :=
  HeavyFacts v (1/1760) (margin v B u K) K (Replacement.budget v B u K)
    (lastX v B u K) (room v B u K) (singleC v B u K) (singleW v B u K)
    (singleQ v B u K) (baseMass v B u K) (singleCost v B u K) (singleHi v B u K) z E pay

end FixGraph.Front.Extension
