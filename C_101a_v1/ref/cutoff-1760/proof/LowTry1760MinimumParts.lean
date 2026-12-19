/- Derived from MinimumParts.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowNewMass

noncomputable section
open Classical
namespace FixGraph.Front.Inversion
set_option maxHeartbeats 3200000

variable {V J : Type} [Space V] [Space J]
variable {G : Graph V} {W : V → Prop} {P : J → Prop} {B : J → V → Prop}
variable {i j : J} {x : V}

/-- Characteristic functions suffice, but the all-test formulation
also gives the required summation identities without a fresh argument. -/
def IsSplit (W : V → Prop) (P : J → Prop) (B : J → V → Prop) :=
  ∀ g : V → Int, onS W g = onS P (fun i => onS (B i) g)

def debtIn (G : Graph V) (P : J → Prop) (B : J → V → Prop) :=
  onS P (fun i => debt G (B i))

structure LeastDebt (G : Graph V) (W : V → Prop) (P : J → Prop) (B : J → V → Prop) : Prop where
  split : IsSplit W P B
  low : ∀ B', IsSplit W P B' → debtIn G P B ≤ debtIn G P B'

private theorem detect (W : V → Prop) (x : V) : onS W (fun y => I (y=x)) = I (W x) := by
  have h : onS W (fun y => I (y=x)) = onS (fun y => y=x) (fun y => I (W y)) :=
    eq fun y => Int.mul_comm _ _
  rw [h,onOne]

theorem IsSplit.multiplicity (h : IsSplit W P B) (x : V) :
    size (fun i => P i ∧ B i x) = I (W x) := by
  have u := h (fun y => I (y=x))
  simp only [detect] at u
  rw [onI] at u
  exact u.symm

theorem IsSplit.inside (h : IsSplit W P B) (a : P i) (p : B i x) : W x := by
  have n := single (fun j => nn (P j ∧ B j x)) i
  change I (P i ∧ B i x) ≤ size (fun j => P j ∧ B j x) at n
  rw [h.multiplicity,pos ⟨a,p⟩] at n
  apply one.mp
  have := ind (W x)
  omega

theorem IsSplit.unique (h : IsSplit W P B) (a : P i) (b : P j)
    (p : B i x) (q : B j x) : i=j := by
  apply Classical.byContradiction
  intro ne
  have l := size2 (P:=fun k => P k ∧ B k x) ⟨a,p⟩ ⟨b,q⟩ ne
  rw [h.multiplicity] at l
  have := ind (W x)
  omega

theorem minimizeDebt (G : Graph V) (h : IsSplit W P B) :
    ∃ H, LeastDebt G W P H ∧ debtIn G P H ≤ debtIn G P B := by
  have low (D : J → V → Prop) : 0 ≤ debtIn G P D := by
    apply nonneg
    intro y
    apply Int.mul_nonneg (nn _)
    change 0 ≤ debt G (D y)
    rw [debtSum]
    exact nonneg fun _ => Int.mul_nonneg (nn _) (sz _)
  obtain ⟨H,s,best⟩ := maximize (IsSplit W P) (fun D => -debtIn G P D) 0
    (fun D _ => by have := low D; omega) ⟨B,h⟩
  have u (D : J → V → Prop) (t : IsSplit W P D) : debtIn G P H ≤ debtIn G P D := by
    have := best D t
    omega
  exact ⟨H,⟨s,u⟩,u B h⟩

theorem debtAdd (G : Graph V) (outside : ¬ W x) :
    debt G (fun y => W y ∨ y=x) = debt G W + 2*size (misses G W x) := by
  have a := splitMissing G W x
  unfold debt
  rw [volAdd _ outside,addPoint W x outside]
  grind

theorem debtDrop (G : Graph V) (p : W x) :
    debt G (fun y => W y ∧ y≠x) = debt G W - 2*size (misses G W x) := by
  let U := fun y => W y ∧ y≠x
  have no : ¬ U x := fun v => v.2 rfl
  have a := debtAdd G no
  have b : (fun y => U y ∨ y=x) = W := by
    funext y
    apply propext
    by_cases e : y=x
    · subst y
      simp [p]
    · simp [U,e]
  have c : misses G U x = misses G W x := by
    funext y
    apply propext
    by_cases e : y=x
    · subst y
      simp [misses,G.refl]
    · simp [misses,U,e]
  rw [b,c] at a
  change debt G U = _
  omega

private theorem editTwo (a : P i) (b : P j) (ne : i≠j)
    (f g : J → Int) (same : ∀ v, v≠i → v≠j → f v = g v) :
    onS P g - onS P f = (g i-f i) + (g j-f j) := by
  let U := fun v => P v ∧ v≠i
  let T := fun v => U v ∧ v≠j
  have c (q : J → Int) : onS P q = onS T q + q j + q i := by
    rw [cut (A:=U) (B:=fun v => v=i) (dropPoint P i a),onOne,
        cut (A:=T) (B:=fun v => v=j) (dropPoint U j ⟨b,Ne.symm ne⟩),onOne]
  have eqn : onS T f = onS T g := onEq fun v h => same v h.1.2 h.2
  rw [c g,c f,eqn]
  omega

/-- At a minimizing partition no vertex can strictly improve by
moving to a different label. Empty destinations are included. -/
theorem LeastDebt.stable (h : LeastDebt G W P B) (a : P i) (b : P j)
    (p : B i x) : size (misses G (B i) x) ≤ size (misses G (B j) x) := by
  by_cases ne : i=j
  · subst j
    exact Int.le_refl _
  have q : ¬ B j x := fun t => ne (h.split.unique a b p t)
  let D := fun v y => if v=i then B v y ∧ y≠x else if v=j then B v y ∨ y=x else B v y
  have di : D i = fun y => B i y ∧ y≠x := by funext y; simp [D]
  have dj : D j = fun y => B j y ∨ y=x := by funext y; simp [D,Ne.symm ne]
  have outside (v : J) (u : v≠i) (w : v≠j) : D v = B v := by funext y; simp [D,u,w]
  have splitD : IsSplit W P D := by
    intro f
    have e := editTwo a b ne (fun v => onS (B v) f) (fun v => onS (D v) f)
      (fun v u w => by rw [outside v u w])
    have s : onS (D i) f + f x = onS (B i) f := by
      rw [di]
      exact (show onS (B i) f = onS (fun y => B i y ∧ y≠x) f + f x by
        rw [cut (A:=fun y => B i y ∧ y≠x) (B:=fun v => v=x) (dropPoint (B i) x p),onOne]).symm
    have t : onS (D j) f = onS (B j) f + f x := by
      rw [dj,cut (plusOne q),onOne]
    rw [h.split f]
    omega
  have m := h.low D splitD
  unfold debtIn at m
  have e := editTwo a b ne (fun v => debt G (B v)) (fun v => debt G (D v))
    (fun v u w => by rw [outside v u w])
  rw [di,dj,debtDrop G p,debtAdd G q] at e
  omega

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.minimizeDebt
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.LeastDebt.stable
