/- Derived from RateBands.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760RateFirst
import LowTry1760BandWitness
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

variable {cl : Bool} {bound idx : Rat} {root triple quad : Nat}
variable (g : RateFrame G P L W r K w F ρ R e x eta M count width J β)
include g

/-- Apply the actual sixteen-bin arithmetic, returning to the fixed
original optimum. The incidence and clipping estimates concern one
partition of one enlarged graph even in the improved branch. -/
theorem RateFrame.bandPrice (orig : LeastDebt G W T D) (szT : size T=K)
    (best : Best F (fun z => W z.1) A) (szA : size A=K)
    (c : Chooses F (fun z => W z.1) A f)
    (pk : 1 ≤ k)
    (inc : (over F (fun z => W z.1) A:Rat)*ρ ≤ k*binLag F W r K ρ)
    (active : 2 < M)
    (checked : (starBand cl (if cl then x else 0) (if cl then (K:Rat) else 0)
      (if cl then count else 0) (if cl then width else 0) e eta k J ((M-1)*β) M
      bound idx root triple quad).1 = true) :
    intervalPrice bound (binMass G F W ρ) ((debtIn G T D:Rat)*R*R/2) idx idx
      (starBand cl (if cl then x else 0) (if cl then (K:Rat) else 0)
      (if cl then count else 0) (if cl then width else 0) e eta k J ((M-1)*β) M
      bound idx root triple quad).2 := by
  intro lo hi
  let X := fun z : V × U => W z.1
  let a := bound*idx/16
  let b := bound*(idx+1)/16
  let F1 := (M-1)*β
  let m := k*bandLag J F1 M a
  let peak := m+eta+b/(1-e)
  let capTop := 1+b/(1-e)
  let H := rootVal root
  obtain ⟨b0,d0,j,h⟩ := g.costs
  have pe := Rat.le_trans g.eps.1 g.eps.2
  have small : e < 1 := by have := g.tiny; grind
  have kp : 0 ≤ k := by grind
  have top : k*binLag F W r K ρ ≤ m :=
    Rat.mul_le_mul_of_nonneg_left (lagCap active lo j h) kp
  have pm := Rat.le_trans (Rat.mul_nonneg kp d0) top
  have pb : 0 ≤ b := Rat.le_trans b0 hi
  have side : binMass G F W ρ/(1-e) ≤ b/(1-e) := sideMono small hi
  have pg : 0 ≤ peak := by
    have nonneg := sideNN small pb
    have plus := g.plus
    unfold peak
    grind
  have upper : k*binLag F W r K ρ+eta+binMass G F W ρ/(1-e) ≤ peak := by
    unfold peak
    grind
  cases cl with
  | false =>
    have q : e*capTop+sq peak/4+b ≤ sq H := simpleWitness checked
    have spare : e+sq peak/4+b ≤ sq H := by
      have := Rat.mul_nonneg pe (sideNN small pb)
      unfold capTop at q
      grind
    obtain ⟨pt,pc⟩ := g.simpleRate orig szT best szA c pk inc hi top upper
      (rootNN root) spare
    exact simpleOutput (x:=0) (K:=0) (count:=0) (width:=0) (e:=e) (eta:=eta)
      (k:=k) (root:=root) (triple:=triple) (quad:=quad) active lo hi j h pt pc
  | true =>
    have capU : 1+binMass G F W ρ/(1-e) ≤ capTop := by unfold capTop; grind
    have line := g.line best szA inc hi upper capU
    have tot := Rat.le_trans g.total.1 g.total.2
    have land := Rat.le_trans g.land.1 g.land.2
    obtain ⟨lam,B,pl,pB,rad,rule,cost,tlo,thi⟩ :=
      bandWitness checked pm pb pg pe tot land
    obtain ⟨pt,actual⟩ := g.dual best szA c pk inc pl pB cost top
      (fun hm => line.lines c hm rad rule)
    have splitC : IsSplit X A (blockAt F X A f) := blockSplit best c
    have raw := rawReturn orig (szT.trans szA.symm) g.monoF splitC g.copies g.mass actual
    have bill := g.clip orig szT szA splitC actual tlo thi
    exact cloneOutput (x:=x) (K:=(K:Rat)) (count:=count) (width:=width) (e:=e)
      (eta:=eta) (k:=k) (root:=root) (triple:=triple) (quad:=quad)
      active lo hi j h pt raw bill

end FixGraph.Front.Replacement
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.RateFrame.bandPrice
