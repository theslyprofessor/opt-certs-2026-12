/- Derived from TouchReady.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760TouchRows
noncomputable section
open Classical Private617
namespace FixGraph.Front.Inversion
open FixGraph.Front.Replacement
set_option maxHeartbeats 5800000
set_option maxRecDepth 60000

variable {V : Type} [Space V] {G : Graph V}
variable {P L H W : V → Prop} {B : V → V → Prop}
variable {R U e eta x b a g : Rat} {i j : V} {r : Int}

/-- Only the actual selected cliques and the union W enter these estimates. -/
structure LightPrice (G : Graph V) (P L H W : V → Prop) (B : V → V → Prop)
    (r : Int) (R U e eta x b a g : Rat) : Prop where
  frame : Frame G P r
  tangents : Tangents G r
  heavy : HasHeavy G P L W
  joint : ∀ i, I (P i)=I (H i)+I (L i)
  split : IsSplit W H B
  width : 1 ≤ size H
  room : size H+1 ≤ r
  unit : (r:Rat)*R=1
  eps : 0 ≤ R ∧ R ≤ e
  debt : (debtIn G H B:Rat)*R*R ≤ 2*U
  bound : (beta G W r (size H):Rat)*R*R ≤ b
  pg : 0 ≤ eta
  px : 0 ≤ x
  pa : 0 ≤ a
  dg : -eta ≤ spreadBy W r (size H) R
  dx : spreadBy W r (size H) R ≤ x
  short : ∀ i, L i → 0 ≤ shortBy (sole G P i) r R ∧ shortBy (sole G P i) r R ≤ a
  price : sq a+e ≤ g

def oneTouch (b x eta a e K U : Rat) :=
  min (touchOneCap b x eta a e K) (U+e*(K+x)+a*eta)

def twoTouch (b x eta a e K U g : Rat) :=
  min (touchPairCap b x eta a e K) (2*(U+e*(K+x)+a*eta)+g)

variable (h : LightPrice G P L H W B r R U e eta x b a g)
include h

theorem LightPrice.sub (li : L i) : P i := (jointFacts h.joint i).1 li

theorem LightPrice.nonnegative : 0 ≤ g := by
  have t := h.price
  have e0 := Rat.le_trans h.eps.1 h.eps.2
  have n : 0 ≤ sq a := qSquare _
  grind

theorem LightPrice.pair (li : L i) (lj : L j) (ne : i≠j) :
    touch G (sole G P i) (sole G P j) R ≤ g := by
  have sr : 2 ≤ r := by have := h.room; have := h.width; omega
  exact Rat.le_trans (touchLight h.tangents sr (h.frame.rows i (h.sub li))
    (h.frame.rows j (h.sub lj)) (soleDifferent (h.sub li) ne G)
    h.unit h.eps.2 (h.short i li) (h.short j lj)) h.price

theorem LightPrice.debit (li : L i) :
    touch G (sole G P i) W R ≤ U+e*((size H:Rat)+x)+a*eta := by
  have sr : 2 ≤ r := by have := h.room; have := h.width; omega
  have p := touchSplitRate h.tangents sr (h.frame.rows i (h.sub li))
    (soleApart h.heavy li) h.split h.unit h.eps.2 h.debt h.pg h.dg (h.short i li)
  have t := Rat.mul_nonneg (Rat.le_trans h.eps.1 h.eps.2) h.px
  grind

theorem LightPrice.one (li : L i) :
    touch G (sole G P i) W R ≤ oneTouch b x eta a e (size H:Rat) U := by
  apply leMinCaps _ (h.debit li)
  exact touchOneRate h.tangents h.width h.room
    (h.frame.rows i (h.sub li)) (soleApart h.heavy li) h.unit h.eps.2
    h.bound h.pg h.dg h.dx (h.short i li)

theorem LightPrice.two (li : L i) (lj : L j) (ne : i≠j) :
    touch G (sole G P i) W R + touch G (sole G P j) W R +
      touch G (sole G P i) (sole G P j) R ≤ twoTouch b x eta a e (size H:Rat) U g := by
  apply leMinCaps
  · have rm : size H+2 ≤ r := by
      have m := cutSize h.joint
      have s := size2 li lj ne
      have u := h.frame.order
      omega
    exact touchTwoRate h.tangents (sz H) rm
      (h.frame.rows i (h.sub li)) (soleApart h.heavy li)
      (h.frame.rows j (h.sub lj)) (soleApart h.heavy lj)
      (soleDifferent (h.sub li) ne G) h.unit h.eps.2 h.bound h.pg h.dg h.dx
      (h.short i li) (h.short j lj)
  · have p := h.debit li
    have q := h.debit lj
    have w := h.pair li lj ne
    grind

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.LightPrice.one
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.LightPrice.two
