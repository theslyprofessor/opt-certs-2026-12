/- Derived from PackFee.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Adapted imports and estimates for the three-row argument in the 1,760 proof. -/
import LowNewHighPay
import RankRows

noncomputable section
open Classical
namespace FixGraph.Front.Route
open FixGraph.Front.Replacement Private617.Rank
set_option maxHeartbeats 5000000
set_option maxRecDepth 33000
variable {V : Type} [Space V]

/-- A sum over a disjoint partial partition, taken with a lower
    bound of zero only on points in no part. -/
theorem pack {A J : V → Prop} {Z : V → V → Prop}
    (sub : ∀ j, J j → ∀ x, Z j x → A x)
    (dis : ∀ x j k, J j → J k → Z j x → Z k x → j=k)
    {f : V → Rat} {g : V → V → Rat}
    (covered : ∀ j, J j → ∀ x, Z j x → f x ≤ g j x)
    (left : ∀ x, A x → (∀ j, J j → ¬Z j x) → f x ≤ 0) :
    rows A f ≤ rows J (fun j => rows (Z j) (g j)) := by
  have eq : rows J (fun j => rows (Z j) (g j)) =
      rows J (fun j => rows A (fun x => (I (Z j x):Rat)*g j x)) :=
    qEq fun j p => qRestrict (sub j p) _
  rw [eq,rowsSwap]
  apply qMono
  intro x ax
  by_cases t : ∃ j, J j ∧ Z j x
  · obtain ⟨j,p,z⟩ := t
    have s : ∀ k, k=j → J k := fun _ h => h.symm ▸ p
    have one := rowsOne j (fun k => g k x)
    rw [qRestrict s] at one
    have h : rows J (fun k => (I (Z k x):Rat)*g k x) = g j x := by
      rw [←one]
      apply qEq
      intro k q
      have u : Z k x ↔ k=j := ⟨fun l => dis x k j q p l z, fun a => a.symm ▸ z⟩
      simp only [u]
    rw [h]
    exact covered j p x z
  · have n : ∀ j, J j → ¬Z j x := fun j p z => t ⟨j,p,z⟩
    exact Rat.le_trans (left x ax n) (qNonneg fun j p => by simp [neg (n j p)])

def adjust (G : Graph V) (A : V → Prop) (e : Rat) (f : V → Rat) (x : V) :=
  f x-(e*e/2)*(deg G A x:Rat)
theorem adjustTotal (G : Graph V) (A : V → Prop) (e : Rat) (f : V → Rat) :
    rows A (adjust G A e f) = rows A f-spare G A e := by
  unfold adjust
  rw [qSub,qMul,qCast]
  unfold spare vol
  grind

theorem packFee {G : Graph V} {A J : V → Prop} {Z : V → V → Prop}
    {e : Rat} (pe : 0 ≤ e)
    (sub : ∀ j, J j → ∀ x, Z j x → A x)
    (dis : ∀ x j k, J j → J k → Z j x → Z k x → j=k)
    {f price : V → Rat}
    (bound : ∀ j, J j → rows (Z j) f ≤ price j+spare G (Z j) e)
    (left : ∀ x, A x → (∀ j, J j → ¬Z j x) → f x ≤ 0) :
    rows A f ≤ rows J price+spare G A e := by
  have a0 := Rat.mul_nonneg pe pe
  have a : 0 ≤ e*e/2 := by grind
  have p : rows A (adjust G A e f) ≤ rows J (fun j => rows (Z j) (adjust G (Z j) e f)) := by
    apply pack sub dis
    · intro j pj x _
      have v : deg G (Z j) x ≤ deg G A x := by
        rw [degSize,degSize]
        exact sizeMono fun y h => ⟨sub j pj y h.1,h.2⟩
      have v1 := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr v) a
      unfold adjust
      grind
    intro x ax out
    have b := left x ax out
    have c := Rat.mul_nonneg a (Rat.intCast_nonneg.mpr (dn G A x))
    unfold adjust
    grind
  have q : rows J (fun j => rows (Z j) (adjust G (Z j) e f)) ≤ rows J price := by
    apply qMono
    intro j pj
    rw [adjustTotal]
    have := bound j pj
    grind
  rw [adjustTotal] at p
  grind

end FixGraph.Front.Route
set_option pp.fullNames true in
#print axioms FixGraph.Front.Route.packFee
