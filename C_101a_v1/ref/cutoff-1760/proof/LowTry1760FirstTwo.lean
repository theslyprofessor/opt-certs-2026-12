/- Derived from FirstTwo.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760TwoLists

noncomputable section
open Classical
namespace FixGraph.Front.Inversion
set_option maxHeartbeats 3200000
variable {V : Type} [Space V]
variable {G : Graph V} {W P : V → Prop} {y : V}

private theorem lowerProduct {a b c d : Int} (n : 0 ≤ a) (t : 0 ≤ d)
    (l : a ≤ c) (r : b ≤ d) : 2*a*b ≤ 2*c*d := by
  have x := Int.mul_le_mul_of_nonneg_left r n
  have z := Int.mul_le_mul_of_nonneg_right l t
  grind

theorem firstTwo (h : Best G W P) (m : multi G W P y) :
    let S := sups G P y
    let U := missed G W P y
    ∃ i j, S i ∧ S j ∧ i≠j ∧
      (∀ a, S a → size (U i) ≤ size (U a)) ∧
      (∀ b, S b → b≠i → size (U j) ≤ size (U b)) ∧
      2*size (U i)*size (U j) ≤ clashes G S U ∧
      clashes G S U ≤ clashes G S (home G W P) := by
  intro S U
  obtain ⟨c,d,hc,hd,ne,q,w⟩ := twoLists h m
  obtain ⟨i,si,sm⟩ := minOn (P:=S) (fun i => size (U i)) ⟨c,hc⟩
  have other : ∃ j, S j ∧ j≠i := by
    by_cases b : d=i
    · exact ⟨c,hc,fun eqc => ne (eqc.trans b.symm)⟩
    · exact ⟨d,hd,b⟩
  obtain ⟨j,⟨sj,ji⟩,sm2⟩ := minOn (fun i => size (U i)) other
  refine ⟨i,j,si,sj,Ne.symm ji,sm,fun b p nb => sm2 b ⟨p,nb⟩,Int.le_trans ?_ q,w⟩
  by_cases b : d=i
  · have ci : c≠i := fun eqc => ne (eqc.trans b.symm)
    have f := lowerProduct (sz (U i)) (sz (U c)) (sm d hd) (sm2 c ⟨hc,ci⟩)
    change 2 * size (U i) * size (U j) ≤ 2 * size (U c) * size (U d)
    grind
  · exact lowerProduct (sz (U i)) (sz (U d)) (sm c hc) (sm2 d ⟨hd,b⟩)

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.firstTwo
