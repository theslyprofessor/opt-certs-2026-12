/- Derived from GreedyDebt.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760PartVolume
import LowTry1760RestoreParts

noncomputable section
open Classical
namespace FixGraph.Front.Inversion
set_option maxHeartbeats 3200000

variable {V J : Type} [Space V] [Space J]
variable {G H : Graph V} {W : V → Prop} {P : J → Prop}

private theorem chargeRemove {X Y : V → Prop}
    (cutX : ∀ x, I (W x) = I (X x) + I (Y x))
    (g : size X*size X ≤ onS X (deg G W)) (r k : Int) :
    debt G X + (r-size X)*(r-size X) + (vol G Y + (k-1)*r*r - 2*r*size Y)
      ≤ vol G W + k*r*r - 2*r*size W := by
  have h : onS X (deg G W) = vol G X + onS X (deg G Y) := by
    unfold vol
    rw [←onAdd]
    exact onEq fun x _ => degCut G cutX x
  rw [volCut G cutX,cutSize cutX,debt]
  grind

private theorem addLabel {X Y : V → Prop} {T : J → Prop} {B : J → V → Prop} {i : J}
    (s : IsSplit Y T B) (cutX : ∀ x, I (W x) = I (X x) + I (Y x))
    (splitP : ∀ j, I (P j) = I (T j) + I (j=i)) (o : ¬T i)
    (G : Graph V) (r : Int) :
    ∃ C, IsSplit W P C ∧
      debtIn G P C + deficitSq P C r =
        debt G X + (r-size X)*(r-size X) + (debtIn G T B + deficitSq T B r) := by
  let C := fun j => if j=i then X else B j
  have step (g : (V → Prop) → Int) :
      onS P (fun j => g (C j)) = onS T (fun j => g (B j)) + g X := by
    have eqn (j : J) (a : T j) : g (C j) = g (B j) := by
      have n : j≠i := fun h => o (h ▸ a)
      rw [show C j = B j from if_neg n]
    rw [cut splitP,onOne,onEq eqn,show C i=X from if_pos rfl]
  refine ⟨C,?_,?_⟩
  · intro g
    rw [cut cutX,s g,step (fun A => onS A g),Int.add_comm]
  · unfold debtIn deficitSq
    rw [step (debt G),step (fun A => (r-size A)*(r-size A))]
    omega

/-- A greedy partition for any fixed label set bounding the independence
number. The estimate retains the whole squared imbalance term. -/
theorem greedyDebt (c : cap G W (size P)) (r : Int) :
    ∃ B, IsSplit W P B ∧
      debtIn G P B + deficitSq P B r ≤ vol G W + size P*r*r - 2*r*size W := by
  suffices aux : ∀ n : Nat, size P ≤ (n:Int) →
      ∃ B, IsSplit W P B ∧
        debtIn G P B + deficitSq P B r ≤ vol G W + size P*r*r - 2*r*size W from
    aux (size P).toNat (by omega)
  intro n
  induction n using Nat.strongRecOn generalizing W P with
  | ind n ih =>
    intro hn
    by_cases u : ∃ v, W v
    · obtain ⟨v,w,minimal⟩ := minOn (deg G W) u
      have enough := c (fun x => x=v) (by rintro x rfl; exact w)
        (fun _ _ a b _ => a.trans b.symm)
      rw [show size (fun x => x=v) = 1 from sing v] at enough
      obtain ⟨i,p⟩ := someP (P:=P) (by omega)
      let X := fun x => W x ∧ G.adj v x
      let Y := fun x => W x ∧ ¬G.adj v x
      let T := fun j => P j ∧ j≠i
      have split : ∀ x, I (W x) = I (X x) + I (Y x) := by
        intro x
        by_cases e : G.adj v x <;> simp [I,X,Y,e]
      have t : size T = size P-1 := by
        have h : size T + 1 = size P := apartOne P i p
        omega
      have rem : cap G Y (size T) := by rw [t]; exact capRemove w c
      obtain ⟨B,s,a⟩ := ih (n-1) (by omega) rem (by omega)
      obtain ⟨C,g,b⟩ := addLabel s split (dropPoint P i p) (fun e => e.2 rfl) G r
      have price : size X*size X ≤ onS X (deg G W) := by
        rw [←onConst]
        apply onMono
        intro x h
        have d : size X = deg G W v := (degSize G W v).symm
        rw [d]
        exact minimal x h.1
      have q := chargeRemove split price r (size P)
      rw [t] at a
      exact ⟨C,g,by omega⟩
    · let B := fun _ : J => W
      have none (x : V) : ¬W x := fun w => u ⟨x,w⟩
      have z (f : V → Int) : onS W f = 0 := by simp [onS,I,none,const]
      have m : size W=0 := by simp [size,I,none,const]
      refine ⟨B,?_,?_⟩
      · intro g
        simp only [B,z,onConst,Int.mul_zero]
      · simp only [B,debtIn,deficitSq,debt,vol,z,m,onConst]
        grind

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.greedyDebt
