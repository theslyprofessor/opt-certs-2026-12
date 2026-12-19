/- Derived from TouchFlow.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760FlowBill
import LowTry1760TouchRate
import LowTry1760BundleMean
noncomputable section
open Classical Private617
namespace FixGraph.Front.Inversion
open FixGraph.Front.Replacement
set_option maxHeartbeats 5500000
set_option maxRecDepth 60000

variable {V : Type} [Space V] {G : Graph V}
variable {P : V → Prop} {B : V → V → Prop}
variable {p q w z : V → Rat} {R : Rat} {i j : V}

def lane (G : Graph V) (B : V → V → Prop) (R : Rat) (i j : V) :=
  (hit G B i j:Rat)*R*R

theorem channelSym (G : Graph V) (P : V → Prop) (B : V → V → Prop) (p q : V → Rat) :
    channel G P B p q = channel G P B q p := by
  unfold channel
  rw [exchangeRows]
  apply qEq
  intro l _
  apply qEq
  intro h _
  by_cases a : h=l
  · rw [if_pos a,if_pos a.symm]
  rw [if_neg a,if_neg (Ne.symm a),exchangeRows]
  apply qEq
  intro x _
  apply qEq
  intro y _
  rw [show G.adj y x ↔ G.adj x y from ⟨G.sym,G.sym⟩,Rat.mul_comm (p y) (q x)]

theorem channelMix
    (pn : ∀ x, 0 ≤ p x) (qn : ∀ x, 0 ≤ q x)
    (left : ∀ l x, P l → B l x → p x ≤ w l*R)
    (right : ∀ l x, P l → B l x → q x ≤ z l*R) :
    channel G P B p q ≤ rows P (fun l => w l * rows P (fun h => z h*lane G B R l h)) := by
  unfold channel
  apply qMono
  intro l hl
  rw [←qMul]
  apply qMono
  intro h hh
  by_cases e : l=h
  · simp only [lane,hit,if_pos e,Rat.intCast_ofNat,Rat.mul_zero,Rat.zero_mul]
    exact Rat.le_refl
  rw [lane,hit,if_neg e,if_neg e]
  rw [←qCast,←qRight,←qRight,←qMul,←qMul]
  apply qMono
  intro x hx
  rw [deg,←qCast,←qRight,←qRight,←qMul,←qMul]
  apply qMono
  intro y hy
  have t := Rat.mul_le_mul_of_nonneg_right (left l x hl hx) (qn y)
  have u := Rat.mul_le_mul_of_nonneg_left (right h y hh hy) (Rat.le_trans (pn x) (left l x hl hx))
  have b := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans t u)
    (Rat.intCast_nonneg.mpr (nn (G.adj x y)))
  grind

def concentrated (P : V → Prop) (B : V → V → Prop) (R : Rat) (i : V) (p : V → Rat) :=
  ∀ l x, P l → B l x → p x ≤ (I (l=i):Rat)*R

theorem channelSingle (pi : P i)
    (pn : ∀ x, 0 ≤ p x) (qn : ∀ x, 0 ≤ q x)
    (left : concentrated P B R i p)
    (right : ∀ l x, P l → B l x → q x ≤ z l*R) :
    channel G P B p q ≤ rows P (fun h => z h*lane G B R i h) := by
  have a := channelMix (G:=G) (w:=fun l => (I (l=i):Rat)) pn qn left right
  rw [weightedDelta pi] at a
  exact a

theorem channelDouble (pi : P i) (pj : P j)
    (pn : ∀ x, 0 ≤ p x) (qn : ∀ x, 0 ≤ q x)
    (left : concentrated P B R i p) (right : concentrated P B R j q) :
    channel G P B p q ≤ lane G B R i j := by
  have a := channelSingle (G:=G) (z:=fun h => (I (h=j):Rat)) pi pn qn left right
  rw [weightedDelta pj] at a
  exact a

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.channelSym
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.channelSingle
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.channelDouble
