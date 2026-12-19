/- Derived from FastPair.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760FastInputs

noncomputable section
open Classical Private617
namespace FixGraph.Front.Extension
open Replacement Inversion
set_option maxHeartbeats 13000000
set_option maxRecDepth 75000

def doubleRead (v : Row) (u e K U x η A b : Rat) : Prop :=
  let f := pairWidth v e v.s
  let F := pairFull v
  let t := load v e 2 v.p2
  let Q := Qload t (1+x-u) A
  let D := min (A*t.off) ((1-u)*(2*lower v e + v.p2))
  let d := pairD v.s e U η D
  let C := fullCharge U v.a K x e 2 η Q t.cap A t.c u
  let main := pairCheck U e η x K b v.a (sq v.a+e) Q t.cap A C d (1-2*v.s)
  0 < f ∧ f ≤ F ∧ main f 0 = true ∧ main F (remnant v e 2 v.p2 v.s) = true

theorem endChecks.doubleRead {v : Row} {u e K U x η A b : Rat}
    (s : endChecks v u e K U x η A b) :
    doubleRead v u e K U x η A b := by
  have g := of_decide_eq_true s.1
  have f := g.2.2.2.2.2.2.2.2.2.2
  exact ⟨f.1,f.2,s.2.1,s.2.2.1⟩

theorem doublesNamed {v : Row} {i : Nat} {B u : Rat}
    (ok : fixed v 1760 i B u = true) :
    let K : Rat := (v.n+i : Nat)
    doubleRead v u (1/1760) K (Replacement.budget v B u K) (lastX v B u K)
      (margin v B u K) (room v B u K) (touchBeta v B u K) :=
  endChecks.doubleRead (withPrices.named (withPrices.sound ok))

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.doublesNamed
