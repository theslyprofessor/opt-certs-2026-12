/- Derived from WholeCharge.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760FlatCharge
import LowTry1760CutEnds
noncomputable section
open Classical Private617
namespace FixGraph.Front.Inversion
open FixGraph.Front.Replacement
set_option maxHeartbeats 6300000
set_option maxRecDepth 62000

variable {V : Type} [Space V] {G : Graph V}
variable {P L H W S : V → Prop} {B : V → V → Prop}
variable {R U e eta high b a g Q cap total j c u : Rat} {r : Int}
variable {M : V → Rat}

def fullCharge (U a K high e j eta Q cap total c u : Rat) :=
  U+min (sumCharge a K high e j eta Q (min (a*Q) (cap*total)))
    (max (cutCost a K high e j c u (-eta)) (cutCost a K high e j c u high))/2

private theorem byCut (a K high e j c u d : Rat) :
    sumCharge a K high e j (max 0 (-d)) (c*(1+d-u)) (a*(c*(1+d-u))) =
      cutCost a K high e j c u d := by
  dsimp only [sumCharge,cutCost]
  rw [show j*a+a*(c*(1+d-u))=a*(j+c*(1+d-u)) by grind,
      show K+j+c*(1+d-u)=K+(j+c*(1+d-u)) by grind]
  grind

private theorem tightenHalf {t U A B D : Rat}
    (l : t ≤ U+A/2) (r : t ≤ U+B/2) (hi : B ≤ D) : t ≤ U+min A D/2 := by
  have h (v : Rat) : v/2*2=v := Rat.div_mul_cancel (by grind)
  have a : (t-U)*2 ≤ min A D := leMinCaps (by have := h A; grind) (by have := h B; grind)
  have := h (min A D)
  grind

theorem Allocation.completeCharge
    (h : Allocation G P L H W S B M r R U e eta high b a g Q cap total)
    (n : 2 ≤ size H) (choice : (j=1 ∧ size S ≤ 1) ∨ j=2)
    (q : rows L M ≤ c*(1+spreadBy W r (size H) R-u)) :
    fullCross G P L S B M R ≤ fullCharge U a (size H:Rat) high e j eta Q cap total c u := by
  let d := spreadBy W r (size H) R
  have maxd := maxBoth 0 (-d)
  have new : Allocation G P L H W S B M r R U e (max 0 (-d)) high b a g
      (c*(1+d-u)) cap total :=
    { h with
      basis := { h.basis with pg:=maxd.1, dg:=by change -max 0 (-d) ≤ d; grind }
      fee := q }
  have t := new.flat n choice (minCaps _ _).1
  rw [byCut] at t
  have l := Rat.le_trans (qNonneg (fun i li => (h.norm i li).1)) q
  exact tightenHalf (h.flat n choice Rat.le_refl) t
    (cutEnds a (size H:Rat) high e j c u h.basis.dg h.basis.dx
      (Rat.le_trans h.basis.eps.1 h.basis.eps.2) (by grind) h.basis.pa)

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.Allocation.completeCharge
