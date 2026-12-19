import Counting
import RatRows

noncomputable section
open Classical FixGraph.Front.Replacement
namespace FixGraph.Front.Extension
set_option maxHeartbeats 2500000

variable {V U : Type}

private theorem rAppend (T : V → Prop) (f : V → Rat) (l m : List V) :
    racc T f (l ++ m) = racc T f l + racc T f m := by
  induction l with
  | nil => simp [racc,Rat.zero_add]
  | cons a l ih => simp only [List.cons_append,racc,ih,Rat.add_assoc]

private theorem rFiber (O : V → Prop) (X : U → Prop) (f : V × U → Rat) (i : V) (l : List U) :
    racc (fun a => O a.1 ∧ X a.2) f (l.map (Prod.mk i)) =
      (I (O i):Rat)*racc X (fun x => f (i,x)) l := by
  induction l with
  | nil => simp [racc]
  | cons x l ih =>
    simp only [List.map_cons,racc,ih,both,Rat.intCast_mul,Rat.mul_add,Rat.mul_assoc]

theorem rowsRect [Space V] [Space U] (O : V → Prop) (X : U → Prop) (f : V × U → Rat) :
    rows (fun a => O a.1 ∧ X a.2) f = rows O (fun i => rows X (fun x => f (i,x))) := by
  change racc (fun a => O a.1 ∧ X a.2) f (pairs (Space.points (V:=V)) (Space.points (V:=U))) =
    racc O (fun i => rows X (fun x => f (i,x))) (Space.points (V:=V))
  unfold pairs
  induction (Space.points (V:=V)) with
  | nil => rfl
  | cons i l ih =>
    rw [List.flatMap_cons,rAppend,rFiber,ih,racc]
    rfl

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.rowsRect
