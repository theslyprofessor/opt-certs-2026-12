/- Derived from RestoreParts.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760MinimumParts
import LowTry1760AssignEnergy
import LowTry1760Excess

noncomputable section
open Classical
namespace FixGraph.Front.Inversion
set_option maxHeartbeats 3200000

variable {V : Type} [Space V] {G H : Graph V} {W P : V → Prop}
variable {B : V → V → Prop} {D : V → V → Prop}

theorem localDiff {X : V → Prop} (inc : ∀ x, X x → W x)
    (monoG : ∀ x y, W x → W y → H.adj x y → G.adj x y)
    (x : V) (p : X x) :
      deg G X x - deg H X x ≤ deg G W x - deg H W x := by
    unfold deg onS
    rw [←sub,←sub]
    apply mono
    intro y
    by_cases b : X y
    · rw [pos b,pos (inc y b)]
      exact Int.le_refl _
    · rw [neg b,Int.zero_mul,Int.zero_mul]
      by_cases c : W y
      · rw [pos c,Int.one_mul,Int.one_mul]
        change 0 - 0 ≤ I (G.adj x y) - I (H.adj x y)
        by_cases e : H.adj x y
        · rw [pos e,pos (monoG x y (inc x p) c e)]
          omega
        · rw [neg e]
          have := nn (G.adj x y)
          omega
      · rw [neg c,Int.zero_mul,Int.zero_mul]
        exact Int.le_refl _

/-- Restoring the graph charges each newly added adjacency at most once
per orientation, regardless of which decomposition is chosen. -/
theorem IsSplit.restore (h : IsSplit W P B)
    (monoG : ∀ x y, W x → W y → H.adj x y → G.adj x y) :
    debtIn H P B ≤ debtIn G P B + (vol G W - vol H W) := by
  have row (i : V) (a : P i) :
      debt H (B i) ≤ debt G (B i) + onS (B i) (fun x => deg G W x - deg H W x) := by
    have e : onS (B i) (fun x => deg G (B i) x - deg H (B i) x) ≤
        onS (B i) (fun x => deg G W x - deg H W x) :=
      onMono (localDiff (X:=B i) (W:=W) (fun _ b => h.inside a b) monoG)
    rw [onSub] at e
    unfold debt vol
    omega
  have both := onMono row
  rw [onAdd,←h (fun x => deg G W x - deg H W x),onSub] at both
  exact both

/-- Removing artificial edges and then minimizing the number of internal
nonedges gives a stable decomposition of the original residual. -/
theorem restoreParts (b : Best (augmented H D) W P) :
    let A := augmented H D
    let Z := multi A W P
    ∃ f B, Chooses A W P f ∧ LeastDebt H W P B ∧
        debtIn H P B ≤ 2 * onS Z (fun y => minWidth A W P y (f y)) +
          size Z * size Z - vol A Z + 2 * cost D W := by
  intro A Z
  obtain ⟨f,c⟩ := chooseSmallest b
  have s : IsSplit W P (blockAt A W P f) := blockSplit b c
  obtain ⟨B,good,low⟩ := minimizeDebt H s
  have h := s.restore (G:=A) (H:=H) (fun _ _ _ _ e => Or.inl e)
  have m := addedVolume H W D
  change vol A W ≤ vol H W + 2*cost D W at m
  have p := assignmentCost b c
  change debtIn A P (blockAt A W P f) ≤ 2 * onS Z (fun y => minWidth A W P y (f y)) +
    size Z * size Z - vol A Z at p
  exact ⟨f,B,c,good,by omega⟩

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.IsSplit.restore
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.restoreParts
