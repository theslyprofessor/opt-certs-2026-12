/- Derived from RateReturn.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760RateFrame
import LowTry1760RateBill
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

omit [Space V] [Space U] in
private theorem linearEnd {a t b : Rat} (p : 0 < t) (h : a ≤ b/t) : t*a ≤ b := by
  have u := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt p)
  rw [Rat.div_mul_cancel (by grind),Rat.mul_comm] at u
  exact u

variable (g : RateFrame G P L W r K w F ρ R e x eta M count width J β)
include g

/-- The clipping fee works for the very same optimum as the raw
price. The pivot labels generally do not live in the original type. -/
theorem RateFrame.clip (orig : LeastDebt G W T D) (szT : size T=K)
    (szA : size A=K) (s : IsSplit (fun z => W z.1) A C)
    (internal : (debtIn F A C:Rat)*ρ*ρ ≤ 2*(τ*binLag F W r K ρ))
    (lo : 0 < min 1 (count/(K:Rat))) (hi : min 1 (count/(K:Rat)) ≤ 1) :
    let t := min 1 (count/(K:Rat))
    (debtIn G T D:Rat)*R*R/2 ≤ feeNumer t x eta width count (K:Rat) e/(2*t*(M-1))
      + M*τ/(M-1)*binLag F W r K ρ := by
  intro t
  have p : 1 < M := by have := g.mult; grind
  have q : 0 < M := by grind
  have enough : size A+size L ≤ r := by rw [szA]; exact g.space
  have small : 1 ≤ (size A:Rat) := by rw [szA]; exact Rat.intCast_le_intCast.mpr g.labels
  have total := And.intro (Rat.mul_nonneg (Rat.le_of_lt q) g.total.1) (linearEnd q g.total.2)
  have land := And.intro (Rat.mul_nonneg (Rat.le_of_lt q) g.land.1) (linearEnd q g.land.2)
  obtain ⟨D',opt,bound⟩ := restoreFee g.price g.monoF s g.copies enough small
    p g.caps lo hi g.mass g.unit g.eps.1 g.eps.2 (x:=x) (eta:=eta)
    (by rw [szA]; exact g.window.2) (by rw [szA]; exact g.window.1)
    total land internal
  rw [szA] at bound
  exact Rat.le_trans (leastTransfer orig opt.split (szT.trans szA.symm) R) bound

theorem RateFrame.dual (best : Best F (fun z => W z.1) A) (szA : size A=K)
    (c : Chooses F (fun z => W z.1) A f)
    (pk : 1 ≤ k)
    (inc : (over F (fun z => W z.1) A:Rat)*ρ ≤ k*binLag F W r K ρ)
    (pl : 0 ≤ lam) (pb : 0 ≤ B) (cost : lam+k*B ≤ τ)
    (top : k*binLag F W r K ρ ≤ m)
    (lines : 0 < m → perPoint F (fun z => W z.1) A f r ρ m lam B) :
    0 ≤ τ ∧ (debtIn F A (blockAt F (fun z => W z.1) A f):Rat)*ρ*ρ ≤ 2*(τ*binLag F W r K ρ) := by
  have nd := g.costs.2.1
  have pt : 0 ≤ τ := Rat.le_trans
    (by have := Rat.mul_nonneg (show 0 ≤ k by grind) pb; grind) cost
  refine ⟨pt,?_⟩
  by_cases p : 0 < m
  · have y := billScaled best szA c g.pos pb pl nd inc top (lines p)
    have w := Rat.mul_le_mul_of_nonneg_right cost nd
    grind
  · have y := emptyRate best c g.pos (by grind)
    have z := Rat.mul_nonneg pt nd
    grind

end FixGraph.Front.Replacement
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.RateFrame.clip
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.RateFrame.dual
