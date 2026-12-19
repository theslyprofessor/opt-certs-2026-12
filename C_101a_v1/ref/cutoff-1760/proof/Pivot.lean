import Line
noncomputable section
open Classical
namespace FixGraph.Front
set_option maxHeartbeats 2200000
variable {V C : Type} [Space V] [Space C]
variable {F : C → Graph V} {P : V → Prop} {r : Int}

theorem seen {G : Graph V} (h : Free G (allV V) P) (ind : cap G (allV V) r)
    (n : size P = r) (x : V) : 1 ≤ deg G P x := by
  by_cases b : ∃ z, P z ∧ G.adj x z
  · obtain ⟨z,a,e⟩ := b
    rw [degSize];exact notEmpty (x:=z) ⟨a,e⟩
  have p : ¬ P x := fun hx => b ⟨x,hx,G.refl x⟩
  have t := enlarge h (x:=x) trivial (fun z a e => b ⟨z,a,e⟩)
  have z := ind _ t.inside t.sep
  rw [addPoint P x p] at z;omega

theorem insideDegree {G : Graph V} (h : Free G (allV V) P) {x : V} (p : P x) :
    deg G P x = 1 := by
  rw [degSize]
  have a : size (fun y => P y ∧ G.adj x y) = size (fun y => y=x) := by
    apply szEq;intro y
    exact ⟨fun q => (h.sep _ _ p q.1 q.2).symm,by intro hy;subst y;exact ⟨p,G.refl x⟩⟩
  exact a.trans (sing x)

theorem budgetAt (p : Paint (complete V) F) (colors : num C = r)
    (n : size P = r) (i : C) (x : V) (a : ¬P x) :
    onS (fun j => j ≠ i) (fun j => deg (F j) P x - 1) ≤ 1 := by
  have e := degreeSum p x P
  have z : onS P (fun y => I ((complete V).e x y)) = onS P (fun _ => 1) := by
    apply onEq
    intro y hy
    exact pos (show x≠y from fun t => a (t.symm ▸ hy))
  rw [z,onConst,n,neg a] at e
  have m : onS (fun j => j ≠ i) (fun j => deg (F j) P x) ≤
      sum (fun j => deg (F j) P x) := by
    apply mono
    intro j
    have t := dn (F j) P x
    change I (j≠i) * deg (F j) P x ≤ deg (F j) P x
    rcases ind (j≠i) with h|h <;> simp [h,t]
  rw [onSub,onConst,others,colors]
  omega

theorem picked (p : Paint (complete V) F) (hr : 4 ≤ r)
    (n : num V = r*r+1) (colors : num C = r) (capF : ∀ i, cap (F i) (allV V) r) :
    ∃ j P, Free (F j) (allV V) P ∧ size P = r ∧
       (∀ x, deg (F j) P x = 1 ∨ deg (F j) P x = 2) ∧
       size (fun x => deg (F j) P x = 2) ≤ r := by
  obtain ⟨i,Q,cl,e⟩ := existsLine p hr n colors capF
  let U := fun j => j≠i
  have B : onS U (fun j => onS (outside Q) (fun x => deg (F j) Q x - 1)) ≤
       onS (outside Q) (fun _ => 1) := by
    rw [onSwap]
    exact onMono (fun x h => budgetAt p colors e _ x h)
  have small : ∃ j, U j ∧ onS (outside Q) (fun x => deg (F j) Q x - 1) ≤ r := by
    apply Classical.byContradiction;intro no
    have m : onS U (fun _ => r+1) ≤ onS U
        (fun j => onS (outside Q) (fun x => deg (F j) Q x - 1)) := by
      apply onMono;intro j hj
      have z : ¬ onS (outside Q) (fun x => deg (F j) Q x - 1) ≤ r := fun v => no ⟨j,hj,v⟩
      omega
    have b := Int.le_trans m B
    have t := cutSize (cover Q)
    rw [allSize,n,e] at t
    rw [onConst,onConst,show size U = r-1 from (others i).trans (by rw [colors])] at b
    grind
  obtain ⟨j,hj,total⟩ := small
  have free := different p cl hj
  have two (x : V) : deg (F j) Q x = 1 ∨ deg (F j) Q x = 2 := by
    by_cases h : Q x
    · exact Or.inl (insideDegree free h)
    have b := budgetAt p colors e i x h
    have z (k : C) : 0 ≤ I (k≠i) * (deg (F k) Q x - 1) := by
      by_cases t : k ≠ i
      · have := seen (different p cl t) (capF k) e x
        rw [pos t,Int.one_mul];omega
      · rw [neg t,Int.zero_mul];omega
    have m := single z j
    rw [pos hj,Int.one_mul] at m
    have upper := Int.le_trans m b
    have := seen free (capF j) e x
    omega
  refine ⟨j,Q,free,e,two,?_⟩
  rw [← partitionSize (Q:=outside Q) (fun x h => show ¬ Q x from
      fun t => by have := insideDegree free t; omega)]
  have id : onS (outside Q) (fun x => I (deg (F j) Q x = 2)) =
      onS (outside Q) (fun x => deg (F j) Q x - 1) := by
    apply onEq;intro x _
    rcases two x with h|h <;> simp [h,I]
  rw [id]
  exact total
end FixGraph.Front
set_option pp.fullNames true in
#print axioms FixGraph.Front.picked
