/- Derived from SimplexLists.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760CapBasics
import RatRows
noncomputable section
open Classical Private617
namespace FixGraph.Front.Inversion
open FixGraph.Front.Replacement
set_option maxHeartbeats 4000000

variable {V : Type} [Space V]
variable {H : V → Prop} {s m π : V → Rat} {i j : V} {D E : Rat}

def atom (i t : V) := (I (t=i):Rat)

theorem atomRows (hi : H i) (f : V → Rat) :
    rows H (fun t => atom i t*f t) = f i := by
  have hh : ∀ t, t=i → H t := by intro t h; rw [h]; exact hi
  unfold atom
  rw [← qRestrict hh]
  have eq : rows (fun t => t=i) f = rows (fun t => t=i) (fun _ => f i) :=
    qEq fun t (e:t=i) => congrArg f e
  rw [eq,qConst,show size (fun t => t=i)=1 from sing i,Rat.intCast_ofNat,Rat.one_mul]

theorem atomUnit (hi : H i) : rows H (atom i) = 1 := by
  simpa only [Rat.mul_one] using atomRows hi (fun _ => 1)

omit [Space V] in
theorem atomPos (i j : V) : 0 ≤ atom i j := by
  exact Rat.intCast_nonneg.mpr (nn _)

theorem atomLoad (hi : H i) (ps : ∀ t, H t → 0 ≤ s t) : s i ≤ rows H s := by
  rw [←atomRows hi s]
  apply qMono
  intro x h
  have := ps x h
  by_cases e : x=i
  · rw [atom,pos e,Rat.intCast_ofNat,Rat.one_mul]; exact Rat.le_refl
  · rw [atom,neg e,Rat.intCast_ofNat,Rat.zero_mul]; exact this

/-- A probability distribution on the low-list corners. The budget
slack can be assigned to any one heavy row, including an exempt row. -/
structure LossMixture (H : V → Prop) (D E : Rat) (m π : V → Rat) : Prop where
  ord : D ≤ E
  positive : 0 < D
  prob : rows H π = 1
  nn : ∀ t, H t → 0 ≤ π t
  covers : ∀ t, H t → E-(E-D)*π t ≤ m t

theorem makeMixture (hi : H i) (pd : 0 < D) (ps : ∀ t, H t → 0 ≤ s t)
    (xs : rows H s ≤ E-D) (up : ∀ t, H t → E-s t ≤ m t) :
    ∃ π, LossMixture H D E m π := by
  have n := qNonneg ps
  by_cases h : D=E
  · refine ⟨atom i, by grind, pd, atomUnit hi, fun t _ => atomPos i t, ?_⟩
    intro t ht
    have := atomLoad ht ps
    have := up t ht
    grind
  let f := 1/(E-D)
  let g := 1-f*rows H s
  have p : 0 < E-D := by grind
  have q : f*(E-D)=1 := Rat.div_mul_cancel (by grind)
  have a : 0 ≤ f := by
    unfold f
    rw [Rat.div_def,Rat.one_mul]
    exact Rat.le_of_lt (Rat.inv_pos.mpr p)
  have b : 0 ≤ g := by
    have := Rat.mul_le_mul_of_nonneg_left xs a
    unfold g
    grind
  refine ⟨fun t => f*s t + g*atom i t, by grind, pd, ?_, ?_, ?_⟩
  · rw [qAdd,qMul,qMul,atomUnit hi]
    unfold g
    grind
  · intro t ht
    have n₁ := Rat.mul_nonneg a (ps t ht)
    have n₂ := Rat.mul_nonneg b (atomPos i t)
    grind
  · intro t ht
    have n₁ := Rat.mul_nonneg (Rat.le_of_lt p) (Rat.mul_nonneg b (atomPos i t))
    have n₂ := congrArg (fun x => x*s t) q
    have n₃ := up t ht
    grind

theorem LossMixture.sumLE (g : LossMixture H D E m π) (hi : H i) (hj : H j) (ne : i ≠ j) :
    π i+π j ≤ 1 := by
  rw [←atomRows hi π,←atomRows hj π,←qAdd,←g.prob]
  apply qMono
  intro x h
  have := g.nn x h
  by_cases a : x=i
  · rw [atom,atom,pos a,neg (show x ≠ j by grind),Rat.intCast_ofNat,
        Rat.intCast_ofNat,Rat.zero_mul,Rat.one_mul,Rat.add_zero]
    exact Rat.le_refl
  · rw [atom,neg a,Rat.intCast_ofNat,Rat.zero_mul,Rat.zero_add]
    by_cases b : x=j
    · rw [atom,pos b,Rat.intCast_ofNat,Rat.one_mul]; exact Rat.le_refl
    · rw [atom,neg b,Rat.intCast_ofNat,Rat.zero_mul]; exact this

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.makeMixture
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.LossMixture.sumLE
