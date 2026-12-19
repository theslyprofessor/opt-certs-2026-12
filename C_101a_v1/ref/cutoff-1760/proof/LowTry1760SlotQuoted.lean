/- Derived from SlotQuoted.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760SlotDecode
import LowTry1760SlotTransition
import LowTry1760SlotAllocation
import LowTry1760WholeCharge
import LowTry1760FastPair
noncomputable section
open Classical Private617
namespace FixGraph.Front.Extension
open Replacement Inversion
set_option maxHeartbeats 12000000
set_option maxRecDepth 80000

def pairedCost (v : Row) (B u K : Rat) :=
  let e := (1:Rat)/1760
  let τ := load v e 2 v.p2
  fullCharge (Replacement.budget v B u K) v.a K (lastX v B u K) e 2 (margin v B u K)
    (serviceBudget v B u K 2 v.p2) τ.cap (room v B u K) τ.c u

def pairedQuote (v : Row) (B u K y extra : Rat) :=
  let e := (1:Rat)/1760
  PairQuote (Replacement.budget v B u K) e (margin v B u K) (lastX v B u K)
    K (touchBeta v B u K) v.a (sq v.a+e) (serviceBudget v B u K 2 v.p2)
    (load v e 2 v.p2).cap (room v B u K) (pairedCost v B u K) (doubleMinimum v B u K)
    (1-2*v.s) y extra

def pairedCheck (v : Row) (B u K y extra : Rat) :=
  let e := (1:Rat)/1760
  pairCheck (Replacement.budget v B u K) e (margin v B u K) (lastX v B u K)
    K (touchBeta v B u K) v.a (sq v.a+e) (serviceBudget v B u K 2 v.p2)
    (load v e 2 v.p2).cap (room v B u K) (pairedCost v B u K) (doubleMinimum v B u K)
    (1-2*v.s) y extra

variable {v : Row} {i : Nat} {B u K y extra : Rat}

theorem pairedDecoded (h : pairedCheck v B u K y extra = true) :
    pairedQuote v B u K y extra := pairDecoded h

theorem pairAcceptance (ok : fixed v 1760 i B u = true) :
    let K : Rat := ((v.n+i:Nat):Int)
    let f := pairWidth v (1/1760) v.s
    let F := pairFull v
    0 < f ∧ f ≤ F ∧ pairedQuote v B u K f 0 ∧
      pairedQuote v B u K F (remnant v (1/1760) 2 v.p2 v.s) := by
  intro K f F
  unfold K
  rw [Rat.intCast_natCast]
  have tail := doublesNamed ok
  exact ⟨tail.1,tail.2.1,
    pairedDecoded (v:=v) (B:=B) (u:=u) (K:=((v.n+i:Nat):Rat)) (y:=f) (extra:=0) tail.2.2.1,
    pairedDecoded (v:=v) (B:=B) (u:=u) (K:=((v.n+i:Nat):Rat)) (y:=F)
      (extra:=remnant v (1/1760) 2 v.p2 v.s) tail.2.2.2⟩

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.pairAcceptance
