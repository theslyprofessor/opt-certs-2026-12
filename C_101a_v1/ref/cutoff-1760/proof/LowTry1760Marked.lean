/- Derived from Marked.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowNewColouring
import Exceptions
noncomputable section
open Classical
namespace FixGraph.Front
set_option maxHeartbeats 2400000
variable {V C : Type} [Space V] [Space C]

/-- Each chosen ordered pair inserts an undirected edge. A single orientation suffices. -/
def augmented (G : Graph V) (D : V → V → Prop) : Graph V where
  adj x y := G.adj x y ∨ D x y ∨ D y x
  refl x := Or.inl (G.refl x)
  sym h := h.elim (fun a => Or.inl (G.sym a)) (fun a => Or.inr a.symm)

def cost (D : V → V → Prop) (W : V → Prop) :=
  onS W (fun x => onS W (fun y => I (D x y)))

def payers (c : V → V → C) (D : V → V → Prop) (W : V → Prop) (i : C) :=
  fun x => W x ∧ ∃ y, W y ∧ D x y ∧ c x y = i

theorem budget (c : V → V → C) (D : V → V → Prop) (W : V → Prop) (U : C → Prop) :
    onS U (fun i => size (payers c D W i)) ≤ cost D W := by
  let E := fun i x y => I (D x y) * I (i = c x y)
  have oneBill (i : C) : size (payers c D W i) ≤ onS W (fun x => onS W (E i x)) := by
    unfold payers
    rw [← onI]
    apply onMono;intro x _
    have z (y : V) : 0 ≤ I (W y) * E i x y :=
      Int.mul_nonneg (nn _) (Int.mul_nonneg (nn _) (nn _))
    by_cases a : ∃ y, W y ∧ D x y ∧ c x y = i
    · rw [pos a]
      obtain ⟨y,wy,dx,b⟩ := a
      have t := single z y
      unfold E at t
      rwa [pos wy,pos dx,pos b.symm,Int.one_mul,Int.one_mul] at t
    · rw [neg a];exact nonneg z
  apply Int.le_trans (onMono (P:=U) (fun i _ => oneBill i))
  rw [onSwap U W]
  apply onMono;intro x _
  rw [onSwap U W]
  apply onMono;intro y _
  have h : onS U (fun i => E i x y) ≤ sum (fun i => E i x y) := by
    apply mono;intro i
    change I (U i) * E i x y ≤ E i x y
    have z : 0 ≤ E i x y := Int.mul_nonneg (nn _) (nn _)
    rcases ind (U i) with a|a <;> simp [a,z]
  apply Int.le_trans h
  unfold E
  rw [mul,sing,Int.mul_one]
  exact Int.le_refl _

omit [Space C] in
theorem unmarked (c : V → V → C) (s : ∀ x y, c x y = c y x)
    (D : V → V → Prop) (W : V → Prop) {i j : C} (ij : i≠j) {k : Int}
    (a : cap (augmented (layer c s j) D) W k) :
    NoLarge (layer c s i) (fun x => W x ∧ ¬ payers c D W i x) k := by
  intro A t cl
  apply a _ (fun x h => (t x h).1)
  intro x y u v e
  apply Classical.byContradiction
  intro n
  have xy : c x y = i := (cl x y u v).resolve_left n
  rcases e with q|q|q
  · exact ij (xy.symm.trans (q.resolve_left n))
  · exact (t x u).2 ⟨(t x u).1,y,(t y v).1,q,xy⟩
  · exact (t y v).2 ⟨(t y v).1,x,(t x u).1,q,(s y x).trans xy⟩

/-- Total price in all foreign colours, with a single charge for each inserted pair. -/
theorem markedBound (c : V → V → C) (s : ∀ x y, c x y = c y x)
    (D : V → V → Prop) (W : V → Prop) (j : C) {k r : Int} (hk : 1 ≤ k)
    (colors : num C = r) (caps : ∀ i, cap (layer c s i) (allV V) r)
    (a : cap (augmented (layer c s j) D) W k) :
    vol (layer c s j) W + (r-1)*(size W*(3*k+1)-r*(k*(2*k+1))) ≤
       size W*(r+size W-1) + k*cost D W := by
  let F := layer c s
  have p : Paint (complete V) F := by
    constructor
    · intro x y h
      exact ⟨fun _ => h,fun _ => ⟨c x y,Or.inr rfl⟩⟩
    · intro i j x y h l m
      exact (l.resolve_left h).symm.trans (m.resolve_left h)
  have t (x : V) (w : W x) : sum (fun i => deg (F i) W x) = r+size W-1 := by
    have e : (complete V).e x = fun y => y≠x := by
      funext y;exact propext ⟨Ne.symm,Ne.symm⟩
    rw [degreeSum p,colors,pos w,Int.mul_one,e,onI]
    have := apartOne W x w
    omega
  have all : onS (allV C) (fun i => vol (F i) W) = size W*(r+size W-1) := by
    have z : onS (allV C) (fun i => vol (F i) W) = sum (fun i => vol (F i) W) := by
      unfold onS;apply eq;intro i;rw [pos (show allV C i from trivial),Int.one_mul]
    rw [z]
    unfold vol;rw [← onSum,onEq t,onConst]
  let U := fun i => allV C i ∧ i≠j
  have u : size U + 1 = r := (apartOne (allV C) j trivial).trans ((allSize C).trans colors)
  have z : onS U (fun _ => size W*(3*k+1)-r*(k*(2*k+1))) ≤
      onS U (fun i => vol (F i) W + k*size (payers c D W i)) := by
    apply onMono;intro i a'
    exact exceptionCost _ _ _ _ _ hk (unmarked c s D W a'.2 a) (restrictCap (caps i) W)
  rw [cut (A:=U) (B:=fun i => i=j) (dropPoint (allV C) j trivial),onOne] at all
  rw [onConst,show size U = r-1 by omega,onAdd,onMul] at z
  have price := Int.mul_le_mul_of_nonneg_left (budget c D W U) (show 0 ≤ k by omega)
  unfold F at *
  omega
end FixGraph.Front
set_option pp.fullNames true in
#print axioms FixGraph.Front.markedBound
