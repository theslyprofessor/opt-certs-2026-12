/- Derived from Primary.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760ConstructW
import LowTry1760InitialDebt
import LowTry1760ReturnCopies

/-! The primary partition consists of the light rows after assignment
    and any partition of the actual remainder indexed by the other labels. -/
noncomputable section
open Classical FixGraph.Front.Inversion
namespace FixGraph.Front.Extension
set_option maxHeartbeats 2800000

variable {V : Type} [Space V]
variable {G : Graph V} {P L W : V → Prop} {A H : V → V → Prop}
variable {k : V → Int} {w z : Rat}

def lightPart (G : Graph V) (P : V → Prop) (A : V → V → Prop) (i x : V) :=
  sole G P i x ∨ A i x

def primary (G : Graph V) (P L : V → Prop) (A H : V → V → Prop) (i : V) :=
  if L i then lightPart G P A i else H i

theorem lightSplit (t : Removed G P L W A k w z) :
    IsSplit (outside W) L (lightPart G P A) := by
  apply IsSplit.ofCounts
  intro x
  let B := lightPart G P A
  have hi : size (fun i => L i ∧ B i x) ≤ 1 := by
    apply szLeOne
    rintro i j ⟨li,p|p⟩ ⟨lj,q|q⟩
    · exact q.2 i (t.sub i li) p.1
    · exact False.elim (notSole (t.assigned j x lj q).1 i p)
    · exact False.elim (notSole (t.assigned i x li p).1 j q)
    · exact t.unique i j x li lj p q
  change size (fun i => L i ∧ B i x) = I (outside W x)
  by_cases wx : W x
  · rw [neg (show ¬ outside W x from fun n => n wx)]
    have n := sz (fun i => L i ∧ B i x)
    apply Classical.byContradiction
    intro ne
    exact (t.exactW x).mp wx (someP (P:=fun i => L i ∧ B i x) (by omega))
  rw [pos (show outside W x from wx)]
  have a : ∃ i, L i ∧ B i x :=
    Classical.byContradiction fun n => wx ((t.exactW x).mpr n)
  obtain ⟨i,p⟩ := a
  have l : 1 ≤ size (fun j => L j ∧ B j x) := by
    rw [←sing i]
    exact sizeMono (P:=fun j => j=i) (fun j e => e.symm ▸ p)
  omega

omit [Space V] in
theorem labelCut (subL : ∀ i, L i → P i) (i : V) :
    I (P i) = I (heavyLabels P L i) + I (L i) := by
  by_cases a : L i
  · simp [heavyLabels,I,a,subL i a]
  · simp [heavyLabels,I,a]

theorem primarySplit (t : Removed G P L W A k w z) (s : IsSplit W (heavyLabels P L) H) :
    IsSplit (allV V) P (primary G P L A H) := by
  intro g
  rw [cut (cover W),cut (labelCut t.sub),s g,lightSplit t g]
  have h : onS (heavyLabels P L) (fun i => onS (primary G P L A H i) g) =
      onS (heavyLabels P L) (fun i => onS (H i) g) := by
    apply onEq
    intro i hi
    rw [primary,if_neg hi.2]
  have l : onS L (fun i => onS (primary G P L A H i) g) =
      onS L (fun i => onS (lightPart G P A i) g) := by
    apply onEq
    intro i li
    rw [primary,if_pos li]
  rw [h,l]

theorem primaryDebt (subL : ∀ i, L i → P i) (G : Graph V) (A H : V → V → Prop) :
    debtIn G P (primary G P L A H) =
      debtIn G (heavyLabels P L) H + debtIn G L (lightPart G P A) := by
  unfold debtIn
  rw [cut (labelCut subL)]
  have h : onS (heavyLabels P L) (fun i => debt G (primary G P L A H i)) =
      onS (heavyLabels P L) (fun i => debt G (H i)) := by
    apply onEq
    intro i hi
    rw [primary,if_neg hi.2]
  have l : onS L (fun i => debt G (primary G P L A H i)) =
      onS L (fun i => debt G (lightPart G P A i)) := by
    apply onEq
    intro i li
    rw [primary,if_pos li]
  rw [h,l]

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.primarySplit
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.primaryDebt
