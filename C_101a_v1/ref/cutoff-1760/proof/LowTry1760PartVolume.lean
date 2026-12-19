/- Derived from PartVolume.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760MinimumParts
import LowTry1760SmallLists

noncomputable section
open Classical
namespace FixGraph.Front.Inversion
set_option maxHeartbeats 3200000

variable {V J : Type} [Space V] [Space J]
variable {G : Graph V} {W : V → Prop} {P : J → Prop} {B : J → V → Prop}
variable {r : Int}

theorem IsSplit.total (s : IsSplit W P B) : onS P (fun i => size (B i)) = size W := by
  simpa only [onConst,Int.mul_one] using (s (fun _ => 1)).symm

theorem IsSplit.crossVolume (s : IsSplit W P B) (G : Graph V) :
    vol G W = clashes G P B + onS P (fun i => vol G (B i)) := by
  have degs (x : V) : deg G W x = onS P (fun i => deg G (B i) x) :=
    s (fun y => I (G.adj x y))
  have row (i : J) (p : P i) : onS (B i) (deg G W) = onS P (hit G B i) + vol G (B i) := by
    have d : onS (B i) (deg G W) =
        onS P (fun j => onS (B i) (deg G (B j))) := by
      rw [onEq (fun x _ => degs x),onSwap]
    let T := fun j => P j ∧ j≠i
    have off : onS T (fun j => onS (B i) (deg G (B j))) = onS T (hit G B i) := by
      apply onEq
      intro j t
      exact (if_neg (Ne.symm t.2)).symm
    have same : hit G B i i = 0 := if_pos rfl
    have h : ∀ j, I (P j) = I (T j) + I (j=i) := dropPoint P i p
    rw [d,cut h,onOne,off,cut h,onOne,same,Int.add_zero] <;> rfl
  unfold clashes
  rw [←onAdd,←onEq row,←s (deg G W)] <;> rfl

def deficitSq (P : J → Prop) (B : J → V → Prop) (r : Int) :=
  onS P (fun i => (r-size (B i))*(r-size (B i)))

theorem IsSplit.account (s : IsSplit W P B) (G : Graph V) (r : Int) :
    clashes G P B + deficitSq P B r =
      debtIn G P B + vol G W + size P * r * r - 2*r*size W := by
  have h (i : J) : (r-size (B i))*(r-size (B i)) =
      r*r - 2*r*size (B i) + (debt G (B i)+vol G (B i)) := by
    unfold debt
    grind
  unfold deficitSq debtIn
  rw [onEq (fun i _ => h i),onAdd,onSub,onConst,onMul,s.total,onAdd,s.crossVolume G]
  grind

def surplus (P : J → Prop) (B : J → V → Prop) (r : Int) :=
  onS P (fun i => max (size (B i)-r) 0)

def shortage (P : J → Prop) (B : J → V → Prop) (r : Int) :=
  onS P (fun i => max (r-size (B i)) 0)

theorem IsSplit.balance (s : IsSplit W P B) (r : Int) :
    shortage P B r - surplus P B r = size P*r - size W := by
  have h (i : J) : max (r-size (B i)) 0 - max (size (B i)-r) 0 = r-size (B i) := by omega
  unfold shortage surplus
  rw [←onSub,onEq (fun i _ => h i),onSub,onConst,s.total]

theorem surplusBound (q : ∀ i, P i → 2*(r-1)*(size (B i)-r) ≤ debt G (B i)) :
    2*(r-1)*surplus P B r ≤ debtIn G P B := by
  unfold surplus
  rw [←onMul]
  apply onMono
  intro i p
  by_cases e : 0 ≤ size (B i)-r
  · rw [show max (size (B i)-r) 0 = size (B i)-r by omega]
    exact q i p
  · rw [show max (size (B i)-r) 0 = 0 by omega,Int.mul_zero]
    change 0 ≤ debt G (B i)
    rw [debtSum]
    exact nonneg fun _ => Int.mul_nonneg (nn _) (sz _)

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.IsSplit.account
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.IsSplit.balance
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.surplusBound
