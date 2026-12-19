/- Derived from CopyPeaks.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760HomeBounds
import LowTry1760LocalCopies

noncomputable section
open Classical
namespace FixGraph.Front.Inversion
open FixGraph.Front.Replacement (pull lowCopies)
set_option maxHeartbeats 3400000
set_option maxRecDepth 60000

variable {V U J : Type} [Space V] [Space U] [Space J]
variable {G : Graph V} {P : V → Prop} {r : Int}
variable {F : Graph (V × U)} {A S X : V × U → Prop}

theorem copySurplus (h : Frame G P r) (n : 0 < num U)
    (T : J → Prop) (B : J → V × U → Prop) :
    2*(r-1)*num U * surplus T B (r*num U) ≤ debtIn (pull G Prod.fst) T B := by
  unfold surplus
  rw [←onMul]
  apply onMono
  intro i _
  by_cases e : 0 ≤ size (B i)-r*num U
  · rw [show max (size (B i)-r*num U) 0 = size (B i)-r*num U by omega]
    exact lowCopies h n (B i)
  · rw [show max (size (B i)-r*num U) 0 = 0 by omega,Int.mul_zero]
    change 0 ≤ debt (pull G Prod.fst) (B i)
    rw [debtSum]
    exact nonneg fun _ => Int.mul_nonneg (nn _) (sz _)

/-- Signed deficit bounds use r·n for the nominal size and (r−1)·n
for the quota. Applying a size-r·n frame here would be incorrect. -/
theorem copyPeaks (h : Frame G P r) (n : 0 < num U) (hr : 1 ≤ r)
    (monoF : ∀ x y : V × U, G.adj x.1 y.1 → F.adj x y)
    (b : Best F X A) (subS : ∀ i, S i → A i) :
    let l := 2*(r-1)*num U
    let D := vol F X - vol (pull G Prod.fst) X
    let t := size S*(r*num U)-size (homes F X A S)
    let d := size X-size A*(r*num U)
    l * (-t) ≤ D ∧ l*(t-over F X A+d) ≤ D := by
  intro l D t d
  let C := home F X A
  have pos : 0 ≤ l :=
    Int.mul_nonneg (show 0 ≤ 2*(r-1) by omega) (Int.le_of_lt n)
  have base : l * surplus A C (r*num U) ≤ D :=
    Int.le_trans (copySurplus h n A C)
      (homeDebts (H:=pull G Prod.fst) b (fun x y _ _ => monoF x y))
  have u := subsetGaps subS C (r*num U)
  have q : onS S (fun i => size (C i)) = size (homes F X A S) := (homeSplit F X subS).total
  dsimp only at u
  rw [q] at u
  have a := homeBalance b (r*num U)
  have f := multiBound b
  change shortage A C (r*num U) = surplus A C (r*num U) + size (multi F X A) - d at a
  change -surplus A C (r*num U) ≤ t ∧ t ≤ shortage A C (r*num U) at u
  exact ⟨Int.le_trans (Int.mul_le_mul_of_nonneg_left (by omega) pos) base,
      Int.le_trans (Int.mul_le_mul_of_nonneg_left (by omega) pos) base⟩

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.copyPeaks
