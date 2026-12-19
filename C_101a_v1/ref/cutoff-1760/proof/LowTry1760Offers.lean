/- Derived from Offers.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760AdvanceWindow
noncomputable section
open Classical Private617
namespace FixGraph.Front.Replacement
open FixGraph.Front.Inversion
set_option maxHeartbeats 6800000
set_option maxRecDepth 65000

def spreadCost (v : Row) (B u x : Rat) : Rat :=
  let P := 1/(1-v.w-v.p0)
  min (min B (1-u+x)*(P-1)) ((1-u)*(1-1/P))

def firstOffer (v : Row) (B u K : Rat) : Bool × Rat :=
  let e : Rat := 1/1760
  let η := spreadCost v B u v.x
  let J := endpointBill v 2 e u K η
  let β := endpointBill v v.mult e u K η/(v.mult-1)
  star false 0 0 0 0 e η J β v.mult v.roots

def tighterX (v : Row) (B u K : Rat) : Rat :=
  min v.x ((firstOffer v B u K).2/(1-1/1760))

def nextOffer (v : Row) (B u K : Rat) : Bool × Rat :=
  let e : Rat := 1/1760
  let x := tighterX v B u K
  let A := min B (1-u+x)
  let η := spreadCost v B u x
  let h := load v e 0 v.p0
  let Q := Qload h (1+x-u) A
  let fee := fun M => refinePrice v M e u K x η A
  star true x K (v.mult*Q) (v.mult*min (v.a*Q) (h.cap*A)) e η
    (fee 2) (fee v.mult/(v.mult-1)) v.mult v.nextRoots

def budget (v : Row) (B u K : Rat) : Rat :=
  min (firstOffer v B u K).2 (nextOffer v B u K).2
def lastX (v : Row) (B u K : Rat) :=
  min (tighterX v B u K) (budget v B u K/(1-1/1760))

theorem bothOffers {v : Row} {i : Nat} {B u : Rat}
    (g : fixed v 1760 i B u = true) :
    let K : Rat := ((v.n+i:Nat):Int)
    (firstOffer v B u K).1 = true ∧ (nextOffer v B u K).1 = true := by
  intro K
  unfold K
  rw [Rat.intCast_natCast]
  simp only [fixed, Bool.and_eq_true] at g
  have w := g.1.1.1.1.1.1.1.1.1.1.1.1
  exact ⟨w.1.2,w.2⟩

end FixGraph.Front.Replacement
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.bothOffers
