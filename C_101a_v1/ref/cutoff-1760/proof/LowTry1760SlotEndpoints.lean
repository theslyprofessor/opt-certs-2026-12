/- Derived from SlotEndpoints.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760FastSingles

noncomputable section
open Classical Private617
namespace FixGraph.Front.Extension
open Replacement Inversion
set_option maxHeartbeats 17000000
set_option maxRecDepth 81000

def readHeavy (v : Row) (B u K z E pay : Rat) :=
  Private617.heavy v (1/1760) (margin v B u K) K (Replacement.budget v B u K)
    (lastX v B u K) (room v B u K) (singleC v B u K) (singleW v B u K)
    (singleQ v B u K) (baseMass v B u K) (singleCost v B u K) (singleHi v B u K) z E pay

def readUpper (v : Row) (B u K z : Rat) :=
  readHeavy v B u K z (max z (baseMass v B u K-z)) (z-singleCost v B u K)

variable {v : Row} {i : Nat} {B u K z E pay : Rat}

theorem heavyAtSound (h : readHeavy v B u K z E pay = true) : mainHeavy v B u K z E pay :=
  heavyRead h

def singleRaw (v : Row) (B u K : Rat) :=
  let e := (1:Rat)/1760
  let b := baseMass v B u K
  let h := singleHi v B u K
  let D := singleCost v B u K
  let η := margin v B u K
  readHeavy v B u K v.s (b-v.s) (v.s-D+η) = true ∧
    readHeavy v B u K v.s (b-v.s+η/(2*v.s-e)) (v.s-D) = true ∧
    readUpper v B u K (b/2) = true ∧
    readUpper v B u K (min h (highCorner v e h)) = true ∧
    readUpper v B u K h = true ∧
    readAt v B u K v.s = true ∧
    readAt v B u K (v.V+v.a*factorL v) = true

/-- First split off the irrelevant tests without simplifying any arithmetic
term or the bodies of the two finite grids. -/
theorem finalChecks (ok : fixed v 1760 i B u = true) :
    singleRaw v B u (((v.n+i:Nat):Int):Rat) := by
  rw [Rat.intCast_natCast]
  exact lightsNamed ok

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.finalChecks
