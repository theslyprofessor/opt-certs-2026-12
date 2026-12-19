/- Derived from LightWeights.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760MixedBlocks
noncomputable section
open Classical Private617
namespace FixGraph.Front.Replacement
open FixGraph.Front.Inversion
set_option maxHeartbeats 5000000
set_option maxRecDepth 60000

variable {V : Type} [Space V] {G : Graph V}
variable {P L H W O A D : V → Prop} {B : V → V → Prop}
variable {r : Int} {R t u q : Rat} {x y : V}

theorem weightedZero (p : ∀ i, ¬A i) (f : V → Rat) :
    rows A f = 0 := by
  have h (i : V) (a : A i) : f i = 0 := (p i a).elim
  rw [qEq h,qConst,Rat.mul_zero]

theorem singletonSquare (h : size A ≤ 1) (f : V → Rat) :
    rows A (fun i => sq (f i)) = sq (rows A f) := by
  by_cases p : ∃ i, A i
  · obtain ⟨x,a⟩ := p
    have no (j : V) : ¬(A j ∧ j≠x) := by
      intro t
      have := size2 t.1 a t.2
      omega
    rw [weightedDrop a,weightedDrop a f,
      weightedZero (A:=fun j => A j ∧ j≠x) no,
      weightedZero (A:=fun j => A j ∧ j≠x) no,Rat.zero_add,Rat.zero_add]
  · have no (j : V) : ¬A j := fun a => p ⟨j,a⟩
    rw [weightedZero no,weightedZero no]
    decide +kernel

theorem specialDiag (lights : ∀ f:V→Rat, rows L f=rows O f+rows A f+rows D f)
    (oneA : size A ≤ 1) (oneD : size D ≤ 1) (f : V → Rat) :
    sq (rows A f)+sq (rows D f) ≤ rows L (fun i => sq (f i)) := by
  have n : 0 ≤ rows O (fun i => sq (f i)) := qNonneg fun i _ => rowSqNN (f i)
  rw [lights,singletonSquare oneA f,singletonSquare oneD f]
  grind

def paidGap (G : Graph V) (P : V → Prop) (r : Int) (R : Rat) (w : V → Rat) (i : V) :=
  w i*(bDef G P r i:Rat)*R

theorem lightTotals (G : Graph V) (P : V → Prop) (r : Int) (R : Rat) (w : V → Rat)
    (B : V → V → Prop) (lights : ∀ f:V→Rat, rows L f=rows O f+rows A f+rows D f)
    (oneA : size A ≤ 1) (oneD : size D ≤ 1) :
    let z := slackRow (mixedBlocks G P L B) r R w
    let b:=deficit G P O r w*R
    let s:=deficit G P A r w*R
    let a:=deficit G P D r w*R
    rows L z = -b-s-a ∧ sq s+sq a ≤ rows L (fun i => sq (z i)) := by
  intro z b s a
  let f := paidGap G P r R w
  have value (i : V) (p : L i) : z i = (-1)*f i := by
    unfold z f slackRow paidGap gapAt bDef
    rw [mixedBlocks,if_pos p,Rat.intCast_sub,Rat.intCast_sub]
    grind
  have same (i : V) (p : L i) : sq (z i) = sq (f i) := by
    rw [value i p]
    unfold sq
    grind
  have total (A : V → Prop) : rows A f = deficit G P A r w*R := by
    unfold f paidGap deficit
    rw [qRight]
  constructor
  · rw [qEq value,qMul,lights,total,total,total]
    unfold b s a
    grind
  · have h := specialDiag lights oneA oneD f
    rw [total,total] at h
    rw [qEq same]
    exact h

end FixGraph.Front.Replacement
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.lightTotals
