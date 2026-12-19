/- Derived from SevenEdge.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760SevenType
import LowTry1760LightRates
import LowTry1760FlowPair
noncomputable section
open Classical Private617
namespace FixGraph.Front.Inversion
open FixGraph.Front.Replacement
set_option maxHeartbeats 6200000
set_option maxRecDepth 62000

variable {V : Type} [Space V] {G : Graph V}
variable {P L H W S T : V → Prop} {B : V → V → Prop}
variable {R t u j : Rat} {x y : V} {M : V → Rat}
variable {f : V → V → Rat} {N : V → V → Rat}

theorem weightRaw (nn : ∀ i k, T i → T k → 0 ≤ N i k) :
    (summarySeven S T x y N nn).weight t u j ≤
      tollAt T N (fun i k => myRates S x y t u j i*myRates S x y t u j k) := by
  dsimp only [Seven.weight,summarySeven]
  rw [←feeExpand]
  unfold tollAt
  rw [Rat.div_def,Rat.div_def]
  apply Rat.mul_le_mul_of_nonneg_right _ (by decide +kernel)
  apply qMono
  intro i ti
  apply qMono
  intro k tk
  apply Rat.mul_le_mul_of_nonneg_right _ (nn i k ti tk)
  change Fare.select t u (t*u) (u*u) j (t*j) (u*j) (fee S x y i k) ≤
    myRates S x y t u j i * myRates S x y t u j k
  by_cases ne : i=k
  · subst k
    rw [fee,if_pos rfl]
    exact qSquare _
  rw [fee,if_neg ne,←ratePoint,←ratePoint]
  exact arcBound _ _ _ _ _

omit [Space V] in
theorem lampFee (S : V → Prop) (x y i k : V) :
    Fare.select 0 0 0 0 1 1 1 (fee S x y i k)=specialAt S 1 (fun _ => 1) i k := by
  by_cases ne : i=k
  · rw [fee,if_pos ne,specialAt,if_pos ne]; rfl
  rw [fee,if_neg ne,specialAt,if_neg ne]
  have unit : (1:Rat)/1=1 := by decide +kernel
  simp only [tag,unit,Rat.one_mul]
  repeat' first | rfl | split

theorem lampSum (nn : ∀ i k, T i → T k → 0 ≤ N i k) :
    (summarySeven S T x y N nn).light=tollAt T N (specialAt S 1 (fun _ => 1)) := by
  have e := feeExpand S T x y N 0 0 0 0 1 1 1
  simp only [lampFee,Rat.mul_zero,Rat.mul_one,Rat.zero_add] at e
  exact e.symm

def sevenRate (x y : V) (t u : Rat) (i : V) :=
  if i=x then 1 else if i=y then t else u

theorem edgeSeven
    (pos : ∀ i k, T i → 0 ≤ f i k)
    (rates : ∀ i, T i → 0 ≤ myRates S x y t u j i)
    (col : ∀ l v, P l → mixedBlocks G P L B l v →
      rows T (fun i => myRates S x y t u j i*f i v) ≤
        assignedRate L S M (sevenRate x y t u) j l*R) :
    let N := rawMatrix G P L B f
    (summarySeven S T x y N (fun _ _ => flowNN pos)).weight t u j ≤
      crossing G P L B (assignedRate L S M (sevenRate x y t u) j) R := by
  intro N
  apply Rat.le_trans (weightRaw (fun _ _ => flowNN pos))
  unfold tollAt crossing
  rw [Rat.div_def,Rat.div_def]
  exact Rat.mul_le_mul_of_nonneg_right (flowPrice pos rates col) (by decide +kernel)

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.edgeSeven
