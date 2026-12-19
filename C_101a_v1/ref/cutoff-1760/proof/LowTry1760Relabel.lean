/- Derived from Relabel.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760MinimumParts

noncomputable section
open Classical
namespace FixGraph.Front.Inversion
set_option maxHeartbeats 3200000

variable {V J K : Type} [Space V] [Space J] [Space K]

omit [Space V] [Space K] in
private theorem onEmpty {P : J → Prop} (h : size P ≤ 0) (g : J → Int) : onS P g = 0 := by
  have no (i : J) : ¬P i := by
    intro pi
    have a := apartOne P i pi
    have s := sz (fun j => P j ∧ j≠i)
    omega
  rw [onEq (g:=fun _ => 0) (fun i p => False.elim (no i p)),onConst,Int.mul_zero]

omit [Space V] in
private theorem emptyChange {P : J → Prop} {T : K → Prop} (h : size P = size T)
    (z : size P ≤ 0) (B : J → V → Prop) :
    ∃ C : K → V → Prop, ∀ g : (V → Prop) → Int,
      onS P (fun i => g (B i)) = onS T (fun i => g (C i)) := by
  refine ⟨fun _ _ => False,?_⟩
  intro g
  rw [onEmpty z,onEmpty (P:=T) (by omega)]

omit [Space V] in
theorem relabel {P : J → Prop} {T : K → Prop} (h : size P = size T)
    (B : J → V → Prop) :
    ∃ C : K → V → Prop, ∀ g : (V → Prop) → Int,
      onS P (fun i => g (B i)) = onS T (fun i => g (C i)) := by
  suffices u : ∀ n : Nat, ∀ A : J → Prop, ∀ D : K → Prop,
      size A ≤ (n:Int) → size A = size D →
      ∃ C : K → V → Prop, ∀ g : (V → Prop) → Int,
        onS A (fun i => g (B i)) = onS D (fun i => g (C i)) from
    u (size P).toNat P T (by omega) h
  intro n
  induction n with
  | zero =>
    intro A D small same
    exact emptyChange same (by omega) B
  | succ n ih =>
    intro A D small same
    by_cases z : size A ≤ 0
    · exact emptyChange same z B
    obtain ⟨a,pa⟩ := someP (P:=A) (by omega)
    obtain ⟨d,pd⟩ := someP (P:=D) (by omega)
    let X := fun i => A i ∧ i≠a
    let Y := fun i => D i ∧ i≠d
    have x : size X+1=size A := apartOne A a pa
    have y : size Y+1=size D := apartOne D d pd
    obtain ⟨C,c⟩ := ih X Y (by omega) (by omega)
    let E := fun j => if j=d then B a else C j
    refine ⟨E,?_⟩
    intro g
    have ne : onS Y (fun j => g (E j)) = onS Y (fun j => g (C j)) :=
      onEq (fun j p => by simp only [E,if_neg p.2])
    have ed : E d = B a := if_pos rfl
    rw [cut (A:=X) (B:=fun j => j=a) (dropPoint A a pa),onOne,
        cut (A:=Y) (B:=fun j => j=d) (dropPoint D d pd),onOne,ne,ed,c g]

/-- An estimate on a partition with arbitrary labels transfers to any
already-fixed optimum with the same label count. In particular, labels
taken from a copied pivot set need not be identified with heavy rows. -/
theorem LeastDebt.compare {W : V → Prop} {G : Graph V} {P : J → Prop}
    {T : K → Prop} {B : J → V → Prop} {C : K → V → Prop}
    (opt : LeastDebt G W P B) (s : IsSplit W T C) (h : size P = size T) :
    debtIn G P B ≤ debtIn G T C := by
  obtain ⟨A,a⟩ := relabel h.symm C
  have t : IsSplit W P A := fun g =>
    (s g).trans (a (fun L => onS L g))
  rw [debtIn,debtIn,a (debt G)]
  exact opt.low A t

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.LeastDebt.compare
