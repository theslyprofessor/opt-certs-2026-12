/- Derived from BinCosts.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760GlobalFee
noncomputable section
open Classical Private617
namespace FixGraph.Front.Replacement
set_option maxHeartbeats 3200000
set_option maxRecDepth 60000

variable {V U : Type} [Space V] [Space U]
variable {G : Graph V} {W : V → Prop} {F : Graph (V × U)}
variable {r k : Int} {ρ M J T : Rat}

def binMass (G : Graph V) (F : Graph (V × U)) (W : V → Prop) (ρ : Rat) :=
  let A := fun z : V × U => W z.1
  ((vol F A:Rat)-(vol (pull G Prod.fst) A:Rat))*ρ*ρ/2

def binLag (F : Graph (V × U)) (W : V → Prop) (r k : Int) (ρ : Rat) :=
  -(beta F (fun z => W z.1) (r*num U) k:Rat)*ρ*ρ

theorem gapForm (G : Graph V) (F : Graph (V × U)) (W : V → Prop) (r k : Int)
    (M ρ : Rat) :
    globalGap G F W r k M ρ = binLag F W r k ρ + 2*(M-1)*binMass G F W ρ := by
  let A := fun z : V × U => W z.1
  have h : 2 * binMass G F W ρ = ((vol F A:Rat)-(vol (pull G Prod.fst) A:Rat))*ρ*ρ := by
    rw [Rat.mul_comm]
    exact Rat.div_mul_cancel (by grind)
  unfold globalGap binLag beta
  simp only [Rat.intCast_sub]
  unfold A at h
  rw [show 2*(M-1)*binMass G F W ρ = (M-1)*(2*binMass G F W ρ) by grind,h]
  grind

theorem binLagNN (capF : cap F (fun z => W z.1) k) (q : 2 ≤ r*num U)
    (small : 0 ≤ k) (ρ : Rat) :
    0 ≤ binLag F W r k ρ := by
  let A := fun z : V × U => W z.1
  let s := r*num U
  have a := (turan F A s k (show 1 ≤ s by unfold s; omega) small capF).1
  have b := (turan F A (s-1) k (show 1 ≤ s-1 by unfold s; omega) small capF).1
  have h : beta F A s k ≤ 0 := by unfold beta; unfold bd at a b; grind
  have z : (beta F A s k:Rat) ≤ 0 := Rat.intCast_le_intCast.mpr h
  have t := Rat.mul_nonneg (show 0 ≤ -(beta F A s k:Rat) by grind) (qSquare ρ)
  change 0 ≤ -(beta F A s k:Rat)*ρ*ρ
  grind

theorem binMassNN (extendsG : ∀ x y : V × U, G.adj x.1 y.1 → F.adj x y)
    (W : V → Prop) (ρ : Rat) :
    0 ≤ binMass G F W ρ := by
  let A := fun z : V × U => W z.1
  have e : vol (pull G Prod.fst) A ≤ vol F A := by
    apply onMono
    intro x _
    apply onMono
    intro y _
    change I (G.adj x.1 y.1) ≤ I (F.adj x y)
    by_cases h : G.adj x.1 y.1
    · rw [pos h,pos (extendsG x y h)]
      exact Int.le_refl _
    · rw [neg h]
      exact nn _
  have z := Rat.intCast_le_intCast.mpr e
  have t := Rat.mul_nonneg
    (show 0 ≤ (vol F A:Rat)-(vol (pull G Prod.fst) A:Rat) by grind) (qSquare ρ)
  change 0 ≤ ((vol F A:Rat)-(vol (pull G Prod.fst) A:Rat))*ρ*ρ/2
  apply canR (show (0:Rat)<2 by grind)
  rw [Rat.zero_mul,Rat.div_mul_cancel (by grind)]
  grind

/-- Actual normalized added pair mass b and lag δ satisfy the two
different inequalities in every feedback bin, on a single graph F. -/
theorem binCosts (capF : cap F (fun z => W z.1) k)
    (extendsG : ∀ x y : V × U, G.adj x.1 y.1 → F.adj x y)
    (q : 2 ≤ r*num U) (small : 0 ≤ k) (large : 1 < M)
    (pay2 : globalGap G F W r k 2 ρ ≤ J)
    (payM : globalGap G F W r k M ρ ≤ T) :
    let b := binMass G F W ρ
    let d := binLag F W r k ρ
    0 ≤ b ∧ 0 ≤ d ∧ d+2*b ≤ J ∧ d+2*(M-1)*b ≤ T ∧ b ≤ min J (T/(M-1)/2) := by
  intro b d
  have u : 0 ≤ b := binMassNN extendsG W ρ
  have v : 0 ≤ d := binLagNN capF q small ρ
  rw [gapForm] at pay2 payM
  change d+2*(2-1)*b ≤ J at pay2
  change d+2*(M-1)*b ≤ T at payM
  refine ⟨u,v,by grind,payM,leMinCaps (by grind) ?_⟩
  apply canR (show (0:Rat)<2 by grind)
  rw [Rat.div_mul_cancel (by grind)]
  apply canR (show 0<M-1 by grind)
  rw [Rat.div_mul_cancel (by grind)]
  grind

end FixGraph.Front.Replacement
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.binCosts
