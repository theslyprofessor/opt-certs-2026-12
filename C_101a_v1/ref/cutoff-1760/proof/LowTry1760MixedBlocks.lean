/- Derived from MixedBlocks.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760WeightedRows
import LowTry1760MixPrice
noncomputable section
open Classical Private617
namespace FixGraph.Front.Replacement
open FixGraph.Front.Inversion
set_option maxHeartbeats 5000000
set_option maxRecDepth 60000

variable {V : Type} [Space V] {G : Graph V}
variable {P L H W O A D : V → Prop} {B : V → V → Prop}
variable {r : Int} {R t u q : Rat} {x y : V}

def mixedBlocks (G : Graph V) (P L : V → Prop) (B : V → V → Prop) (v : V) :=
  if L v then sole G P v else B v

omit [Space V] in
theorem jointFacts (joint : ∀ i, I (P i)=I (H i)+I (L i)) (i : V) :
    (L i → P i) ∧ (H i → ¬L i) ∧ (P i → ¬L i → H i) := by
  have e := joint i
  have a := ind (L i)
  have b := ind (H i)
  have c := ind (P i)
  rw [← one (P:=P i),← one (P:=L i),← one (P:=H i)]
  omega

theorem mixedDisjoint (heavy : HasHeavy G P L W) (joint : ∀ i, I (P i)=I (H i)+I (L i))
    (split : IsSplit W H B) :
    ∀ i j x, P i → P j → mixedBlocks G P L B i x → mixedBlocks G P L B j x → i=j := by
  have apart (x i : V) (a : L i) (b : sole G P i x) (c : W x) : False := by
    obtain ⟨j,h,n,f⟩ := heavy x c
    have e := b.2 j h f
    exact n (e.symm ▸ a)
  intro i j x pi pj bi bj
  unfold mixedBlocks at bi bj
  by_cases p : L i
  · rw [if_pos p] at bi
    by_cases m : L j
    · rw [if_pos m] at bj
      exact bj.2 i pi bi.1
    · rw [if_neg m] at bj
      exact (apart x i p bi (split.inside ((jointFacts joint j).2.2 pj m) bj)).elim
  · rw [if_neg p] at bi
    have ih := (jointFacts joint i).2.2 pi p
    by_cases m : L j
    · rw [if_pos m] at bj
      exact (apart x j m bj (split.inside ih bi)).elim
    · rw [if_neg m] at bj
      exact split.unique ih ((jointFacts joint j).2.2 pj m) bi bj

theorem mixedDebt (frame : Frame G P r) (joint : ∀ i, I (P i)=I (H i)+I (L i))
    (B : V → V → Prop) : debtIn G P (mixedBlocks G P L B) = debtIn G H B := by
  have h (i : V) (p : H i) : debt G (mixedBlocks G P L B i) = debt G (B i) := by
    rw [mixedBlocks,if_neg ((jointFacts joint i).2.1 p)]
  have l (i : V) (p : L i) : debt G (mixedBlocks G P L B i) = 0 := by
    rw [mixedBlocks,if_pos p,debt,cliqueVol (frame.rows i ((jointFacts joint i).1 p))]
    omega
  unfold debtIn
  rw [cut joint,onEq h,onEq l,onConst,Int.mul_zero,Int.add_zero]

theorem mixedUnion (frame : Frame G P r) (g : Tangents G r)
    (heavy : HasHeavy G P L W) (joint : ∀ i, I (P i)=I (H i)+I (L i))
    (split : IsSplit W H B) (unit : (r:Rat)*R=1)
    (w : V → Rat) (weights : ∀ i, P i → 0 ≤ w i ∧ w i ≤ 1) :
    let z := slackRow (mixedBlocks G P L B) r R w
    edgeBill G P (mixedBlocks G P L B) w * R * R ≤ (debtIn G H B:Rat)*R*R +
      (sq (rows P z) - rows P (fun i => sq (z i))) +
      R * (sq (rows P w) - rows P (fun i => sq (w i))) := by
  have n : 0 ≤ r := by rw [←frame.order]; exact sz _
  have h := weightedUnion g n unit (mixedDisjoint heavy joint split)
    (show size P ≤ r by have := frame.order; omega) w weights
  rw [mixedDebt frame joint] at h
  exact h

end FixGraph.Front.Replacement
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.mixedUnion
