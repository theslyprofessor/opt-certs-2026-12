/- Derived from BundleSafe.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760BundleChoice
noncomputable section
open Classical
namespace FixGraph.Front.Replacement
set_option maxHeartbeats 4300000
set_option maxRecDepth 60000

variable {V J : Type} [Space V] [Space J]
variable {H : J → Prop} {p : J → V → Rat}

theorem rowAtom {f : J → Rat} {i : J} (hi : H i) (nn : ∀ k, H k → 0 ≤ f k) :
    f i ≤ rows H f := by
  have u : 0 ≤ rows (fun j => H j ∧ j≠i) f := qNonneg fun j a => nn j a.1
  rw [weightedDrop hi]
  grind

theorem rowBoth {f : J → Rat} {i j : J} (hi : H i) (hj : H j) (ne : i≠j)
    (nn : ∀ k, H k → 0 ≤ f k) : f i+f j ≤ rows H f := by
  have h := rowAtom (H:=fun k => H k ∧ k≠i) (i:=j) ⟨hj,Ne.symm ne⟩
    (f:=f) (fun k a => nn k a.1)
  rw [weightedDrop hi]
  grind

/-- If a unary obstruction costs two, and a pair obstruction costs
at least two between the two directions, this bound excludes both. -/
theorem safeBundle (defaultPoint : V) (law : ∀ i, H i → BundleLaw (p i))
    (F : J → J → V → V → Rat) (diag : ∀ i x y, F i i x y=F i i x x)
    (nn : ∀ i j x y, H i → H j → 0 ≤ F i j x y)
    (cheap : bundleScore H p F < 2) :
    ∃ t : J → V, (∀ i, H i → 0 < p i (t i)) ∧
      (∀ i, H i → F i i (t i) (t i) < 2) ∧
      ∀ i j, H i → H j → i ≠ j → F i j (t i) (t j)+F j i (t j) (t i)<2 := by
  obtain ⟨t,s,a⟩ := bundleChoice F diag defaultPoint law
  let g := fun i j => F i j (t i) (t j)
  let f := fun i => rows H (g i)
  have h : rows H f < 2 := by change rows H f ≤ _ at a; grind
  have c (i : J) (hi : H i) (j : J) (hj : H j) : 0 ≤ g i j := nn i j _ _ hi hj
  have k (i : J) (hi : H i) : 0 ≤ f i := qNonneg (c i hi)
  refine ⟨t,s,?_,?_⟩
  · intro i hi
    have d : F i i (t i) (t i) ≤ rows H f :=
      Rat.le_trans (rowAtom (f:=g i) hi (c i hi)) (rowAtom (f:=f) hi k)
    grind
  · intro i j hi hj ne
    have x : F i j (t i) (t j) ≤ f i := rowAtom (f:=g i) hj (c i hi)
    have y : F j i (t j) (t i) ≤ f j := rowAtom (f:=g j) hi (c j hj)
    have z := rowBoth hi hj ne k
    grind

end FixGraph.Front.Replacement
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.safeBundle
