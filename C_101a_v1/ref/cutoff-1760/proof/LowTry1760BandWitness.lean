/- Derived from BandWitness.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760Attained
import LowTry1760RatePivot
import LowTry1760BandPrice

noncomputable section
open Classical Private617
namespace FixGraph.Front.Replacement
open FixGraph.Front.Inversion
set_option maxHeartbeats 4500000
set_option maxRecDepth 40000
variable {x K count width e eta k J F L bound idx : Rat}
variable {root triple quad : Nat}

theorem bandWitness
    (check : (starBand true x K count width e eta k J F L bound idx root triple quad).1 = true) :
    let a := bound*idx/16
    let b := bound*(idx+1)/16
    let m := k*bandLag J F L a
    let peak := m+eta+b/(1-e)
    let cap := 1+b/(1-e)
    let H := rootVal root
    let z := rootVal triple
    let z4 := rootVal quad
    let t := min 1 (count/K)
    0 ≤ m → 0 ≤ b → 0 ≤ peak → 0 ≤ e → 0 ≤ count/L → 0 ≤ width/L →
    ∃ lam B, 0 ≤ lam ∧ 0 ≤ B ∧ Radius b peak (width/L) e (count/L) H z z4 ∧
      lineRule m peak cap H z z4 lam B ∧
      lam+k*B ≤ bandRate true e eta k J F L bound idx root triple quad ∧
      0 < t ∧ t ≤ 1 := by
  intro a b m peak cap H z z4 t nm nb ng ne nn nd
  change decide (e + sq peak/4 + lineInc b peak (width/L) e (count/L) 2 ≤ sq H ∧
    sq peak/12+3*e/4+lineInc b peak (width/L) e (count/L) 3/4 ≤ sq z ∧
    sq peak/24+2*e/3+lineInc b peak (width/L) e (count/L) 4/9 ≤ sq z4 ∧
    0 < t ∧ t ≤ 1) = true at check
  obtain ⟨p2,p3,p4,pt,ct⟩ := of_decide_eq_true check
  obtain ⟨μ,B,l,h,rule,cost⟩ := attained (peak:=peak) (cap:=cap) (k:=k) (z4:=z4) nm
    (rootNN root) (rootNN triple)
  exact ⟨μ,B,l,h,⟨nb,ng,nd,ne,nn,rootNN root,rootNN triple,rootNN quad,p2,p3,p4⟩,
    rule,cost,pt,ct⟩

theorem simpleWitness
    (check : (starBand false x K count width e eta k J F L bound idx root triple quad).1 = true) :
    let a := bound*idx/16
    let b := bound*(idx+1)/16
    let m := k*bandLag J F L a
    let peak := m+eta+b/(1-e)
    let cap := 1+b/(1-e)
    e*cap + sq peak/4 + b ≤ sq (rootVal root) := of_decide_eq_true check

end FixGraph.Front.Replacement
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.bandWitness
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.simpleWitness
