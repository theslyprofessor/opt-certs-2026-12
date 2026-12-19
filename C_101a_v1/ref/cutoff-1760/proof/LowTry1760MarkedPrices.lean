/- Derived from MarkedPrices.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760InitialDebt
import LowTry1760PaidGraph

noncomputable section
open Classical Private617
namespace FixGraph.Front.Inversion
open FixGraph.Front.Replacement
set_option maxHeartbeats 4200000
set_option maxRecDepth 60000

variable {V : Type} [Space V] {G : Graph V} {W P L : V → Prop} {r k : Int}

private theorem splitFee {fee beta rho cost t low high : Rat}
    (p : 2 ≤ t)
    (b : beta ≤ 2*cost) (q : fee+beta ≤ 4*cost)
    (l : 2*2*(cost*rho*rho) - beta*rho*rho ≤ low)
    (h : 2*t*(cost*rho*rho) - beta*rho*rho ≤ high) :
    fee*rho*rho ≤ low ∧ (t-1)*(beta*rho*rho) ≤ high := by
  have e := Rat.mul_le_mul_of_nonneg_right q (qSquare rho)
  have f := Rat.mul_le_mul_of_nonneg_right b (qSquare rho)
  have a := Rat.mul_le_mul_of_nonneg_left f (show 0≤t by grind)
  grind

/-- Both multipliers apply to one frozen augmentation and the same
optimal partition of the original graph. β uses the actual residual. -/
theorem markedPrices {w : V → Rat} {ρ e u : Rat} {t : V → V}
    (frame : Frame G P r) (tangent : Tangents G r)
    (subL : ∀ i, L i → P i)
    (heavy : HasHeavy G P L W) (low : ∀ i, L i → 0 ≤ w i)
    (ready : budgeted G P L W w r t)
    (hk : 2 ≤ k) (sizeK : k=r-size L)
    (unit : (r:Rat)*ρ=1) (nn : 0 ≤ ρ) (re : ρ ≤ e)
    (v : Row) (pa : 0 ≤ v.a) (xl : 2 ≤ v.mult)
    (narrow : ∀ i, L i → (bDef G P r i:Rat)*ρ ≤ v.a)
    (capW : ∀ i, L i → v.mult*w i ≤ 1)
    (sumw : rows L w ≤ (load v e 0 v.p0).c * (1+((size W-k*r:Int):Rat)*ρ-u)) :
    let T := heavyLabels P L
    let d := ((size W-k*r:Int):Rat)*ρ
    ∃ B, LeastDebt G W T B ∧
      (debtIn G T B:Rat)*ρ*ρ ≤ err v 2 e u (k:Rat) d ∧
      (v.mult-1)*((beta G W r k:Rat)*ρ*ρ) ≤ err v v.mult e u (k:Rat) d := by
  intro T d
  obtain ⟨B,h,b,a,_⟩ := markedPartition frame subL ready.2.1
  rw [←sizeK] at b a
  have both (M : Rat) (large : 1≤M) (up : M≤v.mult) :
      2*M*((cost (mark G L t) W:Rat)*ρ*ρ) - (beta G W r k:Rat)*ρ*ρ ≤ err v M e u (k:Rat) d := by
    have l (i : V) (p : L i) : M*w i ≤ 1 :=
      Rat.le_trans (Rat.mul_le_mul_of_nonneg_right up (low i p)) (capW i p)
    have lim : M * rows L w ≤ M*(load v e 0 v.p0).c * (1+d-u) := by
      rw [Rat.mul_assoc M (load v e 0 v.p0).c]
      exact Rat.mul_le_mul_of_nonneg_left sumw (by grind)
    exact simultaneous frame tangent subL heavy low ready hk (by omega)
      unit nn re pa narrow large l lim
  have f := Rat.intCast_le_intCast.mpr b
  have g := Rat.intCast_le_intCast.mpr a
  simp only [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_ofNat] at f g
  exact ⟨B,h,splitFee xl f g (both 2 (by grind) xl) (both v.mult (by grind) (by grind))⟩

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.markedPrices
