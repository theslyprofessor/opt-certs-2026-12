/- Derived from RatePivot.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760BinCosts
import LowTry1760CopyPeaks
noncomputable section
open Classical Private617
namespace FixGraph.Front.Replacement
open FixGraph.Front.Inversion
set_option maxHeartbeats 5400000
set_option maxRecDepth 60000

theorem rootNN (i : Nat) : 0 ≤ rootVal i := by
  unfold rootVal
  apply canR (show (0:Rat)<1000000000000 by decide)
  rw [Rat.zero_mul,Rat.div_mul_cancel (by decide)]
  exact Rat.natCast_le_natCast.mpr (Nat.zero_le _)

theorem rootK (l : Nat) (h : sq (rootVal l) ≤ 1) :
    1 ≤ 2/(1+rootVal l) := by
  have p := rootNN l
  unfold sq at h
  have q : rootVal l ≤ 1 := by
    apply Classical.byContradiction
    intro b
    have a := Rat.mul_pos (show 0 < rootVal l-1 by grind) (show 0 < rootVal l+1 by grind)
    grind
  apply canR (show 0 < 1+rootVal l by grind)
  rw [Rat.div_mul_cancel (by grind)]
  grind

private theorem incidenceCost {δ J a t : Rat}
    (nonneg : 0 ≤ a) (small : a < 2) (slack : 4*a ≤ 4*δ+a*a)
    (δj : δ ≤ J) (pt : 0 ≤ t) (lo : sq t ≤ 1-J) :
    a ≤ 2/(1+t)*δ := by
  unfold sq at lo
  have u : 2*t ≤ 2-a := by
    apply Classical.byContradiction
    intro w
    have h := Rat.mul_pos (show 0 < 2*t-2+a by grind) (show 0 < 2*t+2-a by grind)
    grind
  have z := Rat.mul_le_mul_of_nonneg_right u nonneg
  apply canR (show 0 < 1+t by grind)
  rw [Rat.mul_comm _ δ,Rat.mul_assoc,Rat.div_mul_cancel (by grind)]
  grind

private theorem sizedEnergy {E a : Int} {ρ J : Rat} (unit : (a:Rat)*ρ=1)
    (nn : (E:Rat)*ρ*ρ ≤ J) (small : J<1) : E < a*a := by
  have u : (a:Rat)*ρ*((a:Rat)*ρ)=1 := by rw [unit,Rat.one_mul]
  apply Classical.byContradiction
  intro w
  have t := Rat.intCast_le_intCast.mpr (show a*a ≤ E by omega)
  rw [Rat.intCast_mul] at t
  have p := Rat.mul_le_mul_of_nonneg_right t (qSquare ρ)
  grind

theorem fitsNormalized {a E O : Int} {ρ J : Rat} {l : Nat}
    (unit : (a:Rat)*ρ=1) (pos : 0 < ρ) (h : Fits a E O)
    (high : (E:Rat)*ρ*ρ ≤ J) (small : J < 1) (guard : sq (rootVal l) ≤ 1-J) :
    (O:Rat)*ρ ≤ 2/(1+rootVal l)*((E:Rat)*ρ*ρ) := by
  obtain ⟨u,t⟩ := h.2.2 (sizedEnergy unit high small)
  have a1 := Rat.intCast_lt_intCast.mpr u
  have a2 := Rat.intCast_le_intCast.mpr t
  simp only [Rat.intCast_mul,Rat.intCast_ofNat] at a1
  simp only [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_ofNat] at a2
  have z := Rat.mul_lt_mul_of_pos_left a1 pos
  have y := Rat.mul_le_mul_of_nonneg_right a2 (qSquare ρ)
  have v := congrArg (fun x => x*((O:Rat)*ρ)) unit
  exact incidenceCost (Rat.mul_nonneg (Rat.intCast_nonneg.mpr h.2.1) (Rat.le_of_lt pos))
    (by grind) (by grind) high (rootNN l) guard

variable {V U : Type} [Space V] [Space U]
variable {W : V → Prop} {F : Graph (V × U)} {ρ J : Rat} {r K : Int} {l : Nat}

theorem copyLagEq (F : Graph (V × U)) (W : V → Prop) (r K : Int) (ρ : Rat) :
    let X := fun z : V × U => W z.1
    let a := r*num U
    let E := vol F X + K*a*a - 2*a*size X
    binLag F W r K ρ = (E:Rat)*ρ*ρ := by
  intro X a E
  have id : -beta F X a K=E := by unfold beta E; grind
  unfold binLag
  rw [←Rat.intCast_neg,id]

/-- The full-degree pivot uses the unrounded copied order. The bound
is the certificate's actual root denominator, including equality. -/
theorem copyPivot (capF : cap F (fun z => W z.1) K) (q : 1 ≤ r*num U)
    (unit : ((r*num U:Int):Rat)*ρ=1) (pos : 0 < ρ)
    (high : binLag F W r K ρ ≤ J) (small : J<1)
    (guard : sq (rootVal l) ≤ 1-J) :
    ∃ A, Best F (fun z => W z.1) A ∧ size A=K ∧
      (over F (fun z => W z.1) A:Rat)*ρ ≤ 2/(1+rootVal l)*binLag F W r K ρ := by
  let X := fun z : V × U => W z.1
  let a := r*num U
  let E := vol F X+K*a*a-2*a*size X
  have hi : (E:Rat)*ρ*ρ ≤ J := by rw [copyLagEq] at high; exact high
  obtain ⟨A,b,s,f,_⟩ := fullDegree F X K q capF E rfl (sizedEnergy unit hi small)
  rw [copyLagEq]
  exact ⟨A,b,s,fitsNormalized unit pos f hi small guard⟩

end FixGraph.Front.Replacement
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.copyPivot
