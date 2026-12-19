import Secant
import Repair
noncomputable section
open Classical
namespace FixGraph.Front
set_option maxHeartbeats 2000000
variable {V C : Type} [Space V] [Space C]
def complete (V : Type) : Edges V where
  e x y := x ≠ y
  no _ := fun p => p rfl
  sym h := Ne.symm h

def clique (G : Graph V) (P : V → Prop) := ∀ x y, P x → P y → G.adj x y

theorem apartOne (A : V → Prop) (x : V) (h : A x) :
    size (fun y => A y ∧ y≠x) + 1 = size A := by
  have b := cutSize (A:=fun y => A y ∧ y≠x) (B:=fun y => y=x) (dropPoint A x h)
  exact (b.trans (congrArg (fun u => size (fun y => A y ∧ y≠x)+u) (sing x))).symm

theorem others (x : V) : size (fun y => y≠x) = num V - 1 := by
  have e := apartOne (allV V) x trivial
  simp only [allSize, show (fun y => allV V y ∧ y≠x) = (fun y => y≠x) by
    funext y; simp [allV]] at e
  omega

variable {F : C → Graph V} {r : Int}
omit [Space V] [Space C] in
theorem different (paint : Paint (complete V) F)
    {i j} {P : V → Prop} (c : clique (F i) P) (ne : j≠i) :
    Free (F j) (allV V) P := by
  refine ⟨fun _ _ => trivial, ?_⟩
  intro x y hx hy a
  apply Classical.byContradiction
  intro n
  exact ne (paint.unique n a (c _ _ hx hy))

theorem other (n : num C = r) (hr : 2 ≤ r) (i : C) : ∃ j, j≠i := by
  apply someP (P:=fun j => j≠i)
  rw [others,n]; omega

theorem fullDegrees (p : Paint (complete V) F) (x : V) :
    sum (fun i => deg (F i) (allV V) x) = num C + num V - 1 := by
  have e : (complete V).e x = fun y => y≠x := by
    funext y;exact propext ⟨Ne.symm,Ne.symm⟩
  rw [degreeSum p,plain,e,others,pos (show allV V x from trivial)]
  omega

theorem existsLine (p : Paint (complete V) F) (hr : 4 ≤ r)
    (n : num V = r*r+1) (colors : num C = r) (capF : ∀ i, cap (F i) (allV V) r) :
    ∃ i P, clique (F i) P ∧ size P = r := by
  apply Classical.byContradiction; intro no
  have small (i : C) : NoLarge (F i) (allV V) (r-1) := by
    intro P _ h
    obtain ⟨j,ji⟩ := other colors (by omega) i
    have a := capF j P (fun _ _ => trivial) (different p h ji).sep
    have ne : size P ≠ r := fun b => no ⟨i,P,h,b⟩
    omega
  have u := mono (fun i => secant (F i) (allV V) (r-1) r (by omega) (small i) (capF i))
  have total : sum (fun i => vol (F i) (allV V)) =
      num V * (num C + num V - 1) := by
    unfold vol
    rw [← onSum]
    simp only [fullDegrees p,onConst,allSize]
  rw [total,const,allSize,n,colors] at u
  have z := Int.mul_pos (show 0<r by omega) (show 0<r-3 by omega)
  grind
end FixGraph.Front
set_option pp.fullNames true in
#print axioms FixGraph.Front.existsLine
