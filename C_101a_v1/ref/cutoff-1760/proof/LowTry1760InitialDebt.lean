/- Derived from InitialDebt.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760GreedyDebt

noncomputable section
open Classical
namespace FixGraph.Front.Inversion
set_option maxHeartbeats 3200000

variable {V : Type} [Space V] {G H : Graph V} {W P L : V → Prop}
variable {D : V → V → Prop} {r : Int}

theorem internalNN (G : Graph V) (P : V → Prop) (B : V → V → Prop) :
    0 ≤ debtIn G P B := by
  apply nonneg
  intro j
  apply Int.mul_nonneg (nn _)
  change 0 ≤ debt G (B j)
  rw [debtSum]
  exact nonneg fun _ => Int.mul_nonneg (nn _) (sz _)

theorem deficitNN (P : V → Prop) (B : V → V → Prop) (r : Int) :
    0 ≤ deficitSq P B r := by
  have z (x : Int) : 0 ≤ x*x := by
    by_cases h : 0 ≤ x
    · exact Int.mul_nonneg h h
    have t : 0 ≤ -x := by omega
    have := Int.mul_nonneg t t
    grind
  exact nonneg fun _ => Int.mul_nonneg (nn _) (z _)

/-- Any cap on the enlarged graph and any list of potential labels are
enough. No small-excess estimate, analytic price or minimum pivot needed. -/
theorem firstDebt (c : cap (augmented H D) W (size P)) (r : Int) :
    ∃ B, LeastDebt H W P B ∧
      beta H W r (size P) ≤ 2*cost D W ∧
      debtIn H P B + beta H W r (size P) ≤ 4*cost D W := by
  obtain ⟨C,s,h⟩ := greedyDebt c r
  obtain ⟨B,p,e⟩ := minimizeDebt H s
  have a := addedVolume H W D
  have b := s.restore (G:=augmented H D) (H:=H) (fun _ _ _ _ k => Or.inl k)
  have z := internalNN (augmented H D) P C
  have d := deficitNN P C r
  refine ⟨B,p,?_⟩
  unfold beta
  omega

def heavyLabels (P L : V → Prop) := fun x => P x ∧ ¬L x

theorem labelSize (frame : Frame G P r) (subL : ∀ i, L i → P i) :
    size (heavyLabels P L) = r-size L := by
  have d : ∀ i, I (P i) = I (heavyLabels P L i) + I (L i) := by
    intro i
    by_cases l : L i
    · simp [heavyLabels,I,l,subL i l]
    · simp [heavyLabels,I,l]
  have e := cutSize d
  rw [frame.order] at e
  omega

theorem markedPartition (frame : Frame G P r) (subL : ∀ i, L i → P i)
    (c : cap (augmented G D) W (r-size L)) :
    let K := r-size L
    let T := heavyLabels P L
    ∃ B, LeastDebt G W T B ∧
      beta G W r K ≤ 2*cost D W ∧
      debtIn G T B + beta G W r K ≤ 4*cost D W ∧
      2*(r-1)*surplus T B r ≤ debtIn G T B ∧
      shortage T B r = surplus T B r - (size W-K*r) ∧
      clashes G T B + deficitSq T B r = debtIn G T B - beta G W r K := by
  intro K T
  have k : size T = K := labelSize frame subL
  have u : cap (augmented G D) W (size T) := by rw [k]; exact c
  obtain ⟨B,h,p,t⟩ := firstDebt u r
  have z := h.split.balance r
  have d := h.split.account G r
  rw [k] at z d p t
  refine ⟨B,h,p,t,surplusBound (fun i _ => debtLow frame (B i)),by omega,?_⟩
  unfold beta
  omega

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.markedPartition
