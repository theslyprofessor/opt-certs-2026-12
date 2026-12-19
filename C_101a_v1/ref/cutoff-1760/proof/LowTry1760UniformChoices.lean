/- Derived from UniformChoices.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760BundleMean
noncomputable section
open Classical
namespace FixGraph.Front.Replacement
set_option maxHeartbeats 2800000
variable {V : Type} [Space V] {S : V → Prop}

def uniformList (S : V → Prop) (x : V) := (I (S x):Rat)/(size S:Rat)

theorem indicatorSize (S : V → Prop) :
    rows (allV V) (fun x => (I (S x):Rat)) = (size S:Rat) := by
  rw [qCast,onI]
  exact congrArg (fun n : Int => (n:Rat)) (szEq fun _ => ⟨fun h => h.2,fun h => ⟨trivial,h⟩⟩)

theorem uniformLaw (nonempty : 0 < size S) : BundleLaw (uniformList S) := by
  have p := Rat.intCast_pos.mpr nonempty
  constructor
  · intro x
    rw [uniformList,Rat.div_def]
    exact Rat.mul_nonneg (Rat.intCast_nonneg.mpr (nn _))
      (Rat.le_of_lt (Rat.inv_pos.mpr p))
  · unfold uniformList
    simp only [Rat.div_def,qRight,indicatorSize]
    exact Rat.mul_inv_cancel _ (by grind)

theorem uniformActive {x : V} (s : 0 < uniformList S x) : S x := by
  by_cases p : S x
  · exact p
  · rw [uniformList,neg p,Rat.intCast_zero,Rat.div_def,Rat.zero_mul] at s
    grind

theorem uniformCount (S T : V → Prop) :
    meanRow (uniformList S) (fun x => (I (T x):Rat)) =
      (size (fun x => S x ∧ T x):Rat)/(size S:Rat) := by
  rw [meanRow,←indicatorSize (fun x => S x ∧ T x),Rat.div_def,←qRight]
  apply qEq
  intro x _
  rw [uniformList,Rat.div_def,both,Rat.intCast_mul]
  grind

end FixGraph.Front.Replacement
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.uniformLaw
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.uniformCount
