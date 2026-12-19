/- Derived from RateFirst.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760RateReturn
import LowTry1760StarScalar
import LowTry1760CostLines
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

variable {b peak p : Rat}
variable (g : RateFrame G P L W r K w F ρ R e x eta M count width J β)
include g

theorem RateFrame.simpleRate (orig : LeastDebt G W T D) (szT : size T=K)
    (best : Best F (fun z => W z.1) A) (szA : size A=K)
    (c : Chooses F (fun z => W z.1) A f)
    (pk : 1 ≤ k)
    (inc : (over F (fun z => W z.1) A:Rat)*ρ ≤ k*binLag F W r K ρ)
    (hb : binMass G F W ρ ≤ b)
    (top : k*binLag F W r K ρ ≤ m)
    (upper : k*binLag F W r K ρ+eta+binMass G F W ρ/(1-e) ≤ peak)
    (np : 0 ≤ p)
    (rad : e+sq peak/4+b ≤ sq p) :
    0 ≤ k*(p+m/2) ∧ (debtIn G T D:Rat)*R*R/2 ≤
      binMass G F W ρ + k*(p+m/2)*binLag F W r K ρ := by
  let X := fun z : V × U => W z.1
  have s : IsSplit X A (blockAt F X A f) := blockSplit best c
  have z := g.line best szA inc hb upper Rat.le_refl
  have pm := Rat.mul_nonneg (show 0 ≤ k by grind) g.costs.2.1
  have b0 := Rat.le_trans g.costs.1 hb
  have m0 : 0 ≤ m := Rat.le_trans pm top
  have lines := z.simple c m0 np b0 rad
  obtain ⟨pos,t⟩ := g.dual best szA c pk inc (lam:=0) (B:=p+m/2)
    (τ:=k*(p+m/2)) (by grind) (by grind) (by grind) top (fun _ => lines)
  exact ⟨pos,rawReturn orig (szT.trans szA.symm) g.monoF s g.copies g.mass t⟩

/-- Use the two budget lines together for the full-bin peak, before
taking the tighter of the clipped endpoint costs. -/
theorem RateFrame.firstPrice (orig : LeastDebt G W T D) (szT : size T=K)
    (best : Best F (fun z => W z.1) A) (szA : size A=K)
    (c : Chooses F (fun z => W z.1) A f)
    (pk : 1 ≤ k)
    (inc : (over F (fun z => W z.1) A:Rat)*ρ ≤ k*binLag F W r K ρ)
    (active : 2 < M) (np : 0 ≤ p)
    (rad : e*(1+β/(2*(1-e)))+sq (k*J+eta)/4+β/2 ≤ sq p) :
    (debtIn G T D:Rat)*R*R/2 ≤ firstMax J β M (k*(p+k*J/2)) := by
  obtain ⟨b,d,j,h⟩ := g.costs
  have ej := g.tiny
  have pp := Rat.le_trans g.eps.1 g.eps.2
  have t := binRange active d j h
  have b2 : binMass G F W ρ ≤ β/2 := by
    have u := (minCaps J β).2
    apply canR (show (0:Rat)<2 by grind)
    rw [Rat.div_mul_cancel (by grind)]
    have et := Rat.mul_le_mul_of_nonneg_right t (show (0:Rat) ≤ 2 by grind)
    rw [Rat.div_mul_cancel (by grind)] at et
    grind
  have extra : 0 ≤ β/(2*(1-e)) := by
    apply canR (show 0 < 2*(1-e) by grind)
    rw [Rat.zero_mul,Rat.div_mul_cancel (by grind)]
    grind
  have mul := Rat.mul_nonneg pp extra
  have u := firstPeak ej b pk j
  have f := Rat.mul_le_mul_of_nonneg_left
    (show binLag F W r K ρ ≤ J by grind) (show 0 ≤ k by grind)
  obtain ⟨w,plain⟩ := g.simpleRate orig szT best szA c pk inc b2 f
    (peak:=k*J+eta) (by grind) np (by grind)
  exact firstCost active w d j h (g.greedy orig szT) plain

end FixGraph.Front.Replacement
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.RateFrame.simpleRate
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.RateFrame.firstPrice
