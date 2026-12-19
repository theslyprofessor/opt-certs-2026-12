/- Derived from BasePrice.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760RateFrame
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

omit [Space U] in
theorem foldAllCopies (W : V → Prop) (U : Type) [Space U] (f : V → Int) :
    onS (fun z : V × U => W z.1) (fun z => f z.1) = num U*onS W f := by
  unfold onS
  rw [sumPairs,←mul]
  exact eq fun x => const (V:=U) (I (W x)*f x)

omit [Space U] in
theorem fullCopyVolume (G : Graph V) (W : V → Prop) (U : Type) [Space U] :
    vol (pull G Prod.fst) (fun z : V × U => W z.1) = num U*(num U*vol G W) := by
  let X := fun z : V × U => W z.1
  let H := pull G (@Prod.fst V U)
  have row (z : V × U) : deg H X z = num U*deg G W z.1 :=
    foldAllCopies W U (fun x => I (G.adj z.1 x))
  change onS X (deg H X) = _
  rw [onEq (fun z _ => row z),onMul,foldAllCopies W U (deg G W)] <;> rfl

theorem fullCopyBeta (G : Graph V) (W : V → Prop) (r K : Int)
    (hρ : (num U:Rat)*ρ=R) :
    (beta (pull G Prod.fst) (fun z : V × U => W z.1) (r*num U) K:Rat)*ρ*ρ =
      (beta G W r K:Rat)*R*R := by
  unfold beta
  rw [allCopies,fullCopyVolume,←hρ]
  simp only [Rat.intCast_sub,Rat.intCast_mul]
  grind

variable (g : RateFrame G P L W r K w F ρ R e x eta M count width J β)
include g

/-- Sharp bound on the potential of the original residual set from
the two costs of the enlarged graph. No sign assumption on the
original beta, and no substitution of the earlier first pass. -/
theorem RateFrame.basePrice : (beta G W r K:Rat)*R*R ≤ β := by
  have id : binLag F W r K ρ = 2*binMass G F W ρ - (beta G W r K:Rat)*R*R := by
    rw [←fullCopyBeta G W r K g.mass,←doubleMass]
    unfold binLag beta
    simp only [Rat.intCast_sub]
    grind
  have m : 0 < M-1 := by have := g.mult; grind
  obtain ⟨_,n,_,v⟩ := g.costs
  have spare := Rat.mul_nonneg n (Rat.le_of_lt m)
  rw [id] at spare
  apply canR m
  grind

end FixGraph.Front.Replacement
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.RateFrame.basePrice
