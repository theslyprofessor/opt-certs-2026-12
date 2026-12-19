/- Derived from FastSingles.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760FastInputs
import LowTry1760SlotReadA

noncomputable section
open Classical Private617
namespace FixGraph.Front.Extension
open Replacement Inversion
set_option maxHeartbeats 13000000
set_option maxRecDepth 75000

def lightRead (v : Row) (u e K U x η A b : Rat) : Prop :=
  let B := baseWidth v.s e U η
  let hi := 1+U/(1-e)
  let t := load v e 1 v.p1
  let Q := Qload t (1+x-u) A
  let D := min (A*t.off) ((1-u+x)*(lower v e + v.p1))
  let W := oneTouch b x η v.a e K U + (sq v.a+e)*Q
  let C := max W (fullCharge U v.a K x e 1 η Q t.cap A t.c u)
  let main := Private617.heavy v e η K U x A C W Q B D hi
  let upper := fun z => main z (max z (B-z)) (z-D)
  let assigned := readAssigned v e η K U x A C W Q B D
  main v.s (B-v.s) (v.s-D+η) = true ∧
    main v.s (B-v.s+η/(2*v.s-e)) (v.s-D) = true ∧
    upper (B/2) = true ∧ upper (min hi (highCorner v e hi)) = true ∧
    upper hi = true ∧ assigned v.s = true ∧ assigned (v.V+v.a*factorL v) = true

theorem endChecks.lightRead {v : Row} {u e K U x η A b : Rat}
    (s : endChecks v u e K U x η A b) :
    lightRead v u e K U x η A b :=
  s.2.2.2

theorem lightsNamed {v : Row} {i : Nat} {B u : Rat}
    (ok : fixed v 1760 i B u = true) :
    let K : Rat := (v.n+i : Nat)
    lightRead v u (1/1760) K (Replacement.budget v B u K) (lastX v B u K)
      (margin v B u K) (room v B u K) (touchBeta v B u K) :=
  endChecks.lightRead (withPrices.named (withPrices.sound ok))

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.lightsNamed
