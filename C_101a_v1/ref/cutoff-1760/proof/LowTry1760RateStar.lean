/- Derived from RateStar.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760RateBands
noncomputable section
open Classical Private617
namespace FixGraph.Front.Replacement
open FixGraph.Front.Inversion
set_option maxHeartbeats 6800000
set_option maxRecDepth 60000

variable {V U : Type} [Space V] [Space U]
variable {G : Graph V} {P L W T : V → Prop} {F : Graph (V × U)}
variable {A : V × U → Prop} {w : V → Rat} {r K : Int} {D : V → V → Prop}
variable {f : V × U → V × U} {C : V × U → V × U → Prop}
variable {ρ R e x eta M count width J β k τ m B lam : Rat}

variable (g : RateFrame G P L W r K w F ρ R e x eta M count width J β)
include g

/-- The checked star returns a bound on any fixed original minimum.
No assumed pivot size, optimal pricing, assignment bound or choice
of a bin is an input. The branch guard is exactly the certificate. -/
theorem RateFrame.starPrice (orig : LeastDebt G W T D) (szT : size T=K)
    (cl : Bool) (roots : Roots)
    (checked : (star cl (if cl then x else 0) (if cl then (K:Rat) else 0)
      (if cl then count else 0) (if cl then width else 0) e eta J β M roots).1 = true) :
    (debtIn G T D:Rat)*R*R/2 ≤ (star cl (if cl then x else 0) (if cl then (K:Rat) else 0)
      (if cl then count else 0) (if cl then width else 0) e eta J β M roots).2 := by
  apply starEndpoints (b:=binMass G F W ρ) checked (g.greedy orig szT)
  intro hj hM k high rate point lo hi
  obtain ⟨b,d,j,h⟩ := g.costs
  have p : binLag F W r K ρ ≤ J := by grind
  have j0 := Rat.le_trans d p
  have pk : 1 ≤ k := rootK roots.low (by grind)
  have order : 1 ≤ r*num U := by have := g.tall; omega
  obtain ⟨A,best,szA,inc⟩ := copyPivot g.capped order g.unitCopy g.pos p (by grind) lo
  obtain ⟨f,c⟩ := chooseSmallest best
  refine ⟨b,binRange hM d j h,?_,?_⟩
  · exact g.firstPrice orig szT best szA c pk inc hM (rootNN roots.high) hi
  · intro i p s t test
    exact g.bandPrice orig szT best szA c pk inc hM test

end FixGraph.Front.Replacement
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.RateFrame.starPrice
