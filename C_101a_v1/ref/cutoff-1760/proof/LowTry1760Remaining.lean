/- Derived from Remaining.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760Offers
import LowTry1760SingleList

/-! Read endpoint guards directly from the same accepted fixed row. -/
noncomputable section
open Classical Private617
namespace FixGraph.Front.Extension
open Replacement
set_option maxHeartbeats 9000000
set_option maxRecDepth 65000

def margin (v : Row) (B u K : Rat) := spreadCost v B u (tighterX v B u K)
def room (v : Row) (B u K : Rat) := min B (1-u+tighterX v B u K)

def singleCost (v : Row) (B u K : Rat) :=
  let lo := lower v (1/1760)
  let one := load v (1/1760) 1 v.p1
  min (room v B u K * one.off) ((1-u+lastX v B u K)*(lo+v.p1))

def doubleCost (v : Row) (B u K : Rat) :=
  let lo := lower v (1/1760)
  let two := load v (1/1760) 2 v.p2
  min (room v B u K * two.off) ((1-u)*(2*lo+v.p2))

def doubleMinimum (v : Row) (B u K : Rat) :=
  pairD v.s (1/1760) (Replacement.budget v B u K) (margin v B u K) (doubleCost v B u K)

def baseMass (v : Row) (B u K : Rat) :=
  baseWidth v.s (1/1760) (Replacement.budget v B u K) (margin v B u K)

theorem remaining {v : Row} {i : Nat} {B u : Rat}
    (ok : fixed v 1760 i B u = true) :
    let K : Rat := ((v.n+i:Nat):Int)
    v.s ≤ baseMass v B u K/2 ∧ singleCost v B u K < v.s ∧
    margin v B u K ≤ singleCost v B u K ∧ margin v B u K ≤ doubleCost v B u K ∧
    0 < doubleMinimum v B u K ∧ doubleMinimum v B u K ≤ 1-2*v.s := by
  intro K
  unfold K
  rw [Rat.intCast_natCast]
  simp only [fixed,Bool.and_eq_true] at ok
  have p := of_decide_eq_true ok.1.1.1.1.1.1.1.1.1.2
  clear ok
  simp only [Rat.natCast_ofNat] at p
  exact ⟨p.2.2.1,p.2.2.2.2.2.1,p.2.2.2.2.2.2.1,p.2.2.2.2.2.2.2.1,
    p.2.2.2.2.2.2.2.2.1,p.2.2.2.2.2.2.2.2.2.1⟩

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.remaining
