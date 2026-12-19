/- Derived from TouchRows.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760TouchWhole
import LowTry1760TouchFlow
import LowTry1760MixedBlocks
noncomputable section
open Classical Private617
namespace FixGraph.Front.Inversion
open FixGraph.Front.Replacement
set_option maxHeartbeats 5800000
set_option maxRecDepth 60000

variable {V : Type} [Space V] {G : Graph V}
variable {P L H W : V → Prop} {B : V → V → Prop}
variable {R g Q : Rat} {i j : V} {M : V → Rat}

def baseWeight (L : V → Prop) (M : V → Rat) (l : V) : Rat := if L l then M l else 1

theorem laneHeavy (joint : ∀ l, I (P l)=I (H l)+I (L l)) (s : IsSplit W H B)
    (li : L i) (G : Graph V) (R : Rat) (M : V → Rat) :
    rows H (fun h => baseWeight L M h*lane G (mixedBlocks G P L B) R i h) =
      touch G (sole G P i) W R := by
  have t (h : V) (u : H h) : baseWeight L M h*lane G (mixedBlocks G P L B) R i h =
      (onS (B h) (deg G (sole G P i)):Rat)*R*R := by
    have n := (jointFacts joint h).2.1 u
    have d : i≠h := fun e => n (e ▸ li)
    simp only [baseWeight,if_neg n,lane,hit,if_neg d,Rat.one_mul,mixedBlocks,if_pos li]
    rw [cross]
  rw [qEq t,qRight,qRight,qCast,←s (deg G (sole G P i))]
  unfold touch
  rw [cross]

theorem laneLight (li : L i) (lj : L j) (ne : i≠j) (P : V → Prop)
    (G : Graph V) (R : Rat) (B : V → V → Prop) :
    lane G (mixedBlocks G P L B) R i j = touch G (sole G P i) (sole G P j) R := by
  simp only [lane,hit,if_neg ne,mixedBlocks,if_pos li,if_pos lj,touch]

theorem laneSingle (joint : ∀ l, I (P l)=I (H l)+I (L l)) (s : IsSplit W H B)
    (li : L i) (ng : 0 ≤ g) (pn : ∀ j, L j → 0 ≤ M j)
    (q : rows L M ≤ Q)
    (pair : ∀ j, L j → i≠j → touch G (sole G P i) (sole G P j) R ≤ g) :
    rows P (fun h => baseWeight L M h*lane G (mixedBlocks G P L B) R i h) ≤
      touch G (sole G P i) W R + g*Q := by
  have light (j : V) (lj : L j) :
      baseWeight L M j*lane G (mixedBlocks G P L B) R i j ≤ g*M j := by
    rw [baseWeight,if_pos lj,Rat.mul_comm g]
    apply Rat.mul_le_mul_of_nonneg_left _ (pn j lj)
    by_cases e : i=j
    · rw [lane,hit,if_pos e,Rat.intCast_zero,Rat.zero_mul,Rat.zero_mul]
      exact ng
    rw [laneLight li lj e]
    exact pair j lj e
  have h := qMono light
  rw [qMul] at h
  have k := Rat.mul_le_mul_of_nonneg_left q ng
  rw [weightedCut joint,laneHeavy joint s li]
  grind

omit [Space V] in
theorem soleApart (heavy : HasHeavy G P L W) (li : L i) :
    ∀ x, sole G P i x → W x → False := by
  intro x h p
  obtain ⟨l,a,n,f⟩ := heavy x p
  have e := h.2 l a f
  exact n (e.symm ▸ li)

omit [Space V] in
theorem soleDifferent (pi : P i) (ne : i≠j) (G : Graph V) :
    ∀ x, sole G P i x → sole G P j x → False :=
  fun _ a b => ne (b.2 i pi a.1)

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.laneHeavy
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.laneSingle
