/- Derived from ReturnCopies.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760MinimumParts
import LowTry1760PrefixService
import PairChoice

noncomputable section
open Classical
namespace FixGraph.Front.Inversion
open Replacement
set_option maxHeartbeats 3200000

variable {V U J : Type} [Space V] [Space U] [Space J]
variable {W : V → Prop} {P : J → Prop} {B : J → V → Prop}

theorem IsSplit.ofCounts (h : ∀ x, size (fun i => P i ∧ B i x) = I (W x)) :
    IsSplit W P B := by
  intro g
  unfold onS
  simp only [←mul]
  rw [swap (fun i x => I (P i) * (I (B i x) * g x))]
  apply eq
  intro x
  rw [←h x]
  unfold size
  rw [←mulR]
  exact eq fun i => by rw [both,Int.mul_assoc]

def inPair (G : Graph V) (P : J → Prop) (B : J → V → Prop) (x y : V) :=
  onS P (fun i => I (B i x) * (I (B i y)*I (¬G.adj x y)))

theorem pairDebt (G : Graph V) (P : J → Prop) (B : J → V → Prop) :
    debtIn G P B = sum (fun x => sum (fun y => inPair G P B x y)) := by
  have e (i : J) : debt G (B i) =
      sum (fun x => sum (fun y => I (B i x) * (I (B i y)*I (¬G.adj x y)))) := by
    rw [debtSum]
    apply eq
    intro x
    rw [mul]
    have a : size (misses G (B i) x) =
        sum (fun y => I (B i y)*I (¬G.adj x y)) := (onI (B i) (fun y => ¬G.adj x y)).symm
    exact congrArg (fun n => I (B i x) * n) a
  unfold debtIn inPair
  rw [onEq (fun i _ => e i),onSum]
  apply eq
  intro x
  rw [onSum]

private theorem pairExpand (F : V × U → V × U → Int) :
    sum (fun a => sum (F a)) =
    sum (fun x => sum (fun y => sum (fun a => sum (fun b => F (x,a) (y,b))))) := by
  rw [sumPairs]
  apply eq
  intro x
  rw [swap (fun y a => sum (fun b => F (x,a) (y,b)))]
  apply eq
  intro a
  exact sumPairs _

/-- Deleting a positive common-denominator fiber by conditional
averaging cannot increase *normalized* internal debt. The labels J
can be pairs. The returned points and the minimized debt live in V. -/
theorem returnCopies (G : Graph V) {C : J → V × U → Prop}
    (n : 0 < num U)
    (s : IsSplit (fun z : V × U => W z.1) P C) :
    ∃ D, LeastDebt G W P D ∧
      num U * (num U * debtIn G P D) ≤ debtIn (pull G Prod.fst) P C := by
  let F := fun (x y : V) (a b : U) => inPair (pull G Prod.fst) P C (x,a) (y,b)
  have diag (x : V) (a b : U) : F x x a b = 0 := by
    simp [F,inPair,pull,I,G.refl,onConst]
  obtain ⟨t,_,cost⟩ := pairChoice F diag (fun _ u => u) n
  let B := fun i x => C i (x,t x)
  have sb : IsSplit W P B := IsSplit.ofCounts (fun x => s.multiplicity (x,t x))
  obtain ⟨D,p,q⟩ := minimizeDebt G sb
  have l := Int.le_of_lt n
  refine ⟨D,p,Int.le_trans (Int.mul_le_mul_of_nonneg_left
    (Int.mul_le_mul_of_nonneg_left q l) l) ?_⟩
  rw [pairDebt,pairDebt,pairExpand (inPair (pull G Prod.fst) P C)]
  exact cost

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.returnCopies
