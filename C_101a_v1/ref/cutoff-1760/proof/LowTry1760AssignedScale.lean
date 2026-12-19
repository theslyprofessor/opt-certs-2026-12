/- Derived from AssignedScale.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760AssignedPosting

/-! Positivity and choice of a distinguished heavy list. A single list
    is enough below the midpoint, and otherwise any heavy label works. -/
noncomputable section
open Classical Private617 FixGraph.Front.Inversion FixGraph.Front.Replacement
namespace FixGraph.Front.Extension
set_option maxHeartbeats 5800000
set_option maxRecDepth 65000

variable {v : Row} {B u K z w : Rat}

theorem assignedScale
    (left : assignedTests v B u K v.s)
    (right : assignedTests v B u K (v.V+v.a*factorL v))
    (g : LightGuard v (1/1760))
    (pu : 0 ≤ Replacement.budget v B u K) (pn : 0 ≤ margin v B u K)
    (le : margin v B u K ≤ singleCost v B u K)
    (low : v.s ≤ z) (high : z ≤ v.V+v.a*factorL v) (wz : w ≤ z) :
    0 < assignedSize v B u K w ∧ assignedSize v B u K w ≤ baseMass v B u K-v.s ∧
    0 < assignedWidth v z := by
  have cap : max v.s w ≤ v.V+v.a*factorL v := by rw [Rat.max_def]; split <;> grind
  obtain ⟨k,lo,hi,ts⟩ := fromHigh (maxBoth v.s w).1 cap
  have b := lowMix (σ:=v.s) (D:=singleCost v B u K) lo hi
    (Rat.le_trans low high) g.sigma pu pn
  rw [ts] at b
  have p := blendLt lo hi right.2.1 left.2.1
  rw [flatBlend] at p
  have t : assignedSize v B u K w ≤ baseMass v B u K-v.s+
      margin v B u K-singleCost v B u K := lowTop _ _ _ _ _ _
  have h : 0 < assignedSize v B u K w :=
    (show ∀ x y : Rat, 0 < x → x ≤ y → 0 < y from fun _ _ _ _ => by grind) _ _ p b
  have safe := g.safe
  have pw := g.pw
  unfold assignedWidth
  exact ⟨h,by grind,by grind⟩

variable {V : Type} [Space V] {T : V → Prop} {N : V → Rat} {E d : Rat}

theorem assignedPick (n : 2 ≤ size T) (pd : 0 < d) (de : d ≤ E)
    (base : ∀ i, T i → d ≤ N i)
    (joint : ∀ i j, T i → T j → i≠j → d+E ≤ N i + N j) :
    ∃ b, T b ∧
    let a := min (N b) ((d+E)/2)
    let c := d+E-a
    0 < a ∧ a ≤ c ∧ (∀ i, T i → a ≤ N i) ∧ (∀ i, T i → i≠b → c ≤ N i) := by
  have sel : ∃ b, T b ∧ (N b ≤ (d+E)/2 ∨ ∀ j, T j → (d+E)/2 ≤ N j) := by
    by_cases h : ∃ b, T b ∧ N b ≤ (d+E)/2
    · obtain ⟨b,tb,le⟩ := h
      exact ⟨b,tb,Or.inl le⟩
    obtain ⟨b,tb⟩ := someP (P:=T) (by omega)
    refine ⟨b,tb,Or.inr ?_⟩
    intro j tj
    have a : ¬N j ≤ (d+E)/2 := fun l => h ⟨j,tj,l⟩
    grind
  obtain ⟨b,tb,h⟩ := sel
  refine ⟨b,tb,?_⟩
  intro a c
  have pa := shortestFloors pd de (base b tb)
  have oth (j : V) (tj : T j) (ne : j≠b) : c ≤ N j := by
    have hj := joint j b tj tb ne
    unfold c a
    rw [Rat.min_def]
    rcases h with hb|hw
    · split <;> grind
    have high := hw j tj
    split <;> grind
  refine ⟨pa.1,pa.2.1,?_,oth⟩
  intro j tj
  by_cases eq : j=b
  · subst j; exact pa.2.2.1
  exact Rat.le_trans pa.2.1 (oth j tj eq)

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.assignedScale
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.assignedPick
