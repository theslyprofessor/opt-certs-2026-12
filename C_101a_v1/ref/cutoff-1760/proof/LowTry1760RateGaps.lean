/- Derived from RateGaps.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760RatePivot
import LowTry1760LineGraph
noncomputable section
open Classical Private617
namespace FixGraph.Front.Replacement
open FixGraph.Front.Inversion
set_option maxHeartbeats 5600000
set_option maxRecDepth 60000

theorem sideMono {b z e : Rat} (small : e < 1) (le : b ≤ z) :
    b/(1-e) ≤ z/(1-e) := by
  apply canR (show 0 < 1-e by grind)
  rw [Rat.div_mul_cancel (by grind),Rat.div_mul_cancel (by grind)]
  exact le

theorem sideNN {b e : Rat} (small : e < 1) (nn : 0 ≤ b) :
    0 ≤ b/(1-e) := by
  apply canR (show 0 < 1-e by grind)
  rw [Rat.zero_mul,Rat.div_mul_cancel (by grind)]
  exact nn

private theorem stretch {n r z D : Int} {b R ρ e : Rat}
    (hρ : (n:Rat)*ρ=R) (unit : (r:Rat)*R=1)
    (re : R ≤ e) (pe : e<1) (pb : 0 ≤ b)
    (m : (D:Rat)*ρ*ρ=2*b)
    (h : 2*(r-1)*n*z ≤ D) : (z:Rat)*ρ ≤ b/(1-e) := by
  have u := Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr h) (qSquare ρ)
  simp only [Rat.intCast_mul,Rat.intCast_sub,Rat.intCast_ofNat] at u
  have norm : ((r:Rat)-1)*(n:Rat)*ρ=1-R := by
    rw [Rat.mul_assoc,hρ]
    grind
  have q := congrArg (fun a => a*((z:Rat)*ρ)) norm
  by_cases p : 0 ≤ (z:Rat)*ρ
  · have t := Rat.mul_le_mul_of_nonneg_right re p
    apply canR (show 0 < 1-e by grind)
    rw [Rat.div_mul_cancel (by grind)]
    grind
  · exact Rat.le_trans (by grind) (sideNN pe pb)

variable {V U : Type} [Space V] [Space U]
variable {G : Graph V} {P W : V → Prop} {F : Graph (V × U)} {A : V × U → Prop}
variable {r : Int} {ρ R e eta peak capTop : Rat}

theorem doubleMass (G : Graph V) (F : Graph (V × U)) (W : V → Prop) (ρ : Rat) :
    let X := fun z : V × U => W z.1
    ((vol F X-vol (pull G Prod.fst) X:Int):Rat)*ρ*ρ = 2*binMass G F W ρ := by
  intro X
  rw [Rat.intCast_sub,Rat.mul_comm 2]
  exact (Rat.div_mul_cancel (by grind)).symm

theorem massExcess (W : V → Prop) (K r : Int) (hρ : (num U:Rat)*ρ=R) :
    ((size (fun z : V × U => W z.1)-K*(r*num U):Int):Rat)*ρ =
    ((size W-K*r:Int):Rat)*R := by
  rw [allCopies,←hρ]
  simp only [Rat.intCast_sub,Rat.intCast_mul]
  grind

/-- The two-sided cap is uniform over all subfamilies of private
cliques. The division in the denominator uses the original ε. -/
theorem signedBounds (frame : Frame G P r) (n : 0 < num U) (hr : 1 ≤ r)
    (extendsG : ∀ x y : V × U, G.adj x.1 y.1 → F.adj x y)
    (best : Best F (fun z => W z.1) A)
    (hρ : (num U:Rat)*ρ=R) (unit : (r:Rat)*R=1) (re : R ≤ e) (pe : e<1)
    (posit : 0 < ρ) (nn : 0 ≤ eta)
    (floor : -eta ≤ ((size W-size A*r:Int):Rat)*R)
    (top : (over F (fun z => W z.1) A:Rat)*ρ + eta + binMass G F W ρ/(1-e) ≤ peak)
    (capHi : 1 + binMass G F W ρ/(1-e) ≤ capTop)
    (S : V × U → Prop) (sub : ∀ i, S i → A i) :
    let d := ((size S*(r*num U)-size (homes F (fun z => W z.1) A S):Int):Rat)*ρ
    (-peak) ≤ d ∧ d ≤ peak ∧ -(capTop-1) ≤ d := by
  intro d
  obtain ⟨a,b⟩ := copyPeaks frame n hr extendsG best sub
  have lo := stretch hρ unit re pe (binMassNN extendsG W ρ) (doubleMass G F W ρ) a
  have hi := stretch hρ unit re pe (binMassNN extendsG W ρ) (doubleMass G F W ρ) b
  rw [Rat.intCast_neg] at lo
  rw [Rat.intCast_add,Rat.intCast_sub,Rat.add_mul,massExcess W (size A) r hρ] at hi
  have hn := Rat.mul_nonneg (Rat.intCast_nonneg.mpr (overNN _ _ _ best)) (Rat.le_of_lt posit)
  unfold d
  grind

end FixGraph.Front.Replacement
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.signedBounds
