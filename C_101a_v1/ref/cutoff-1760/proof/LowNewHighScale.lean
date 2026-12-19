/- Derived from HighScale.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Adapted imports and estimates for the three-row argument in the 1,760 proof. -/
import LowNewHighBlock
import HighSlope
noncomputable section
open Classical
namespace FixGraph.Front.Route
open FixGraph.Front.Replacement
set_option maxHeartbeats 5600000
set_option maxRecDepth 32000
variable {V : Type} [Space V]
variable {G : Graph V} {P Z : V → Prop} {i j : V} {r : Int}

def crossMass (G : Graph V) (A B : V → Prop) (e : Rat) :=
  e*e*(onS A (deg G B):Rat)
def loss (G : Graph V) (A : V → Prop) (e : Rat) (x : V) :=
  e*(size (misses G A x):Rat)
def spare (G : Graph V) (Z : V → Prop) (e : Rat) :=
  e*e*(vol G Z:Rat)/2
def prod (A B : V → Prop) (e : Rat) (r : Int) :=
  e*((r-size A:Int):Rat)*(e*((r-size B:Int):Rat))

theorem lossSum (G : Graph V) (A B Z : V → Prop)
    (e : Rat) (unit : e*((r-1:Int):Rat)=1) :
    rows Z (fun x => e*(1-loss G A e x-loss G B e x)) =
      e*e*(onS Z (remaining G A B r):Rat) := by
  rw [←qCast,←qMul]
  apply qEq
  intro x _
  unfold loss remaining
  simp only [Rat.intCast_sub,Rat.intCast_ofNat] at unit ⊢
  have t := congrArg (fun u : Rat => e*u) unit
  grind

theorem budgetScale (A B : V → Prop) (e ε : Rat) (pe : 0 ≤ e)
    (unit : e*((r-1:Int):Rat)=1) (sl : e+e*e ≤ ε) (a : size A ≤ r) (b : size B ≤ r) :
    e*e*(((r-1)+(r-size A-1)*(r-size B-1):Int):Rat) ≤ prod A B e r+ε := by
  have p := Rat.intCast_nonneg.mpr (Int.sub_nonneg_of_le a)
  have q := Rat.intCast_nonneg.mpr (Int.sub_nonneg_of_le b)
  have u := Rat.mul_nonneg (Rat.mul_nonneg pe pe) p
  have v := Rat.mul_nonneg (Rat.mul_nonneg pe pe) q
  have t := congrArg (fun x : Rat => e*x) unit
  unfold prod
  simp only [Rat.intCast_mul,Rat.intCast_add,Rat.intCast_sub,Rat.intCast_ofNat] at u v t ⊢
  grind

/-- Charging each group against its own induced volume avoids any
    rounding of the half-density saving and permits empty groups. -/
theorem groupBalance (F : Frame G P r) (m : cap G (allV V) r) (a : P i) (b : P j)
    (ij : i ≠ j) (d : ∀ x, Z x → G.adj x i ∧ G.adj x j)
    (e ε : Rat) (pe : 0 ≤ e) (unit : e*((r-1:Int):Rat)=1) (sl : e+e*e ≤ ε) :
    let A := sole G P i
    let B := sole G P j
    crossMass G A B e ≤ prod A B e r+ε ∧
    rows Z (fun x => e*(1-loss G A e x-loss G B e x)) ≤
      prod A B e r+ε-crossMass G A B e+spare G Z e := by
  have s := budgetScale _ _ e ε pe unit sl (F.limit i a) (F.limit j b)
  have nonneg := Rat.mul_nonneg pe pe
  have upper := (joins F (F.rows i a) (F.rows j b) (apartRows a ij)).1
  have h := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr upper) nonneg
  refine ⟨Rat.le_trans h s,?_⟩
  obtain ⟨v,t⟩ := highBlock F m a b ij d
  have l : debt G Z ≤ vol G Z := by unfold debt at v ⊢;omega
  have l1 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr l) nonneg
  have v1 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr t) nonneg
  rw [lossSum _ _ _ _ e unit]
  unfold crossMass spare
  simp only [Rat.intCast_mul,Rat.intCast_add,Rat.intCast_sub,Rat.intCast_ofNat] at s v1
  grind

end FixGraph.Front.Route
set_option pp.fullNames true in
#print axioms FixGraph.Front.Route.groupBalance
