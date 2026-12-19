/- Derived from FlowCouple.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760TouchFlow
import LowTry1760FlowLayers
noncomputable section
open Classical Private617
namespace FixGraph.Front.Inversion
open FixGraph.Front.Replacement
set_option maxHeartbeats 5300000
set_option maxRecDepth 60000

variable {V : Type} [Space V] {G : Graph V} {P S T : V → Prop}
variable {B : V → V → Prop} {f : V → V → Rat} {F : V → V → Rat}
variable {g R : Rat}

theorem noCouple (h : size S ≤ 1) (T : V → Prop) (F : V → V → Rat) :
    tollAt T F (pairAt S) = 0 := by
  have e (i j : V) : pairAt S i j = 0 := by
    have f : ¬(i≠j ∧ S i ∧ S j) := by
      intro t
      have := size2 t.2.1 t.2.2 t.1
      omega
    exact if_neg f
  simp [tollAt,e,qConst]
  decide +kernel

theorem coupleCap (sub : ∀ i, S i → T i) (small : size S ≤ 2)
    (nn : 0 ≤ g)
    (pt : ∀ i j, S i → S j → i≠j → 0 ≤ F i j ∧ F i j ≤ g) :
    0 ≤ tollAt T F (pairAt S) ∧ tollAt T F (pairAt S) ≤ g := by
  have row (i : V) (ti : T i) :
      0 ≤ rows T (fun j => pairAt S i j*F i j) ∧
      rows T (fun j => pairAt S i j*F i j) ≤ (I (S i):Rat)*g := by
    by_cases si : S i
    · have paid (j : V) (_ : T j) : 0 ≤ pairAt S i j*F i j ∧
          pairAt S i j*F i j ≤ (I (S j):Rat)*g - (I (j=i):Rat)*g := by
        by_cases p : j=i
        · subst j
          simp [pairAt,si] <;> grind
        by_cases sj : S j
        · rw [pairAt,if_pos (And.intro (Ne.symm p) (And.intro si sj)),
            pos sj,neg p,Rat.intCast_zero,Rat.intCast_ofNat,Rat.one_mul]
          have h := pt i j si sj (Ne.symm p)
          grind
        simp [pairAt,sj,p] <;> grind
      have a := qMono (fun j tj => (paid j tj).2)
      rw [qSub,←qRestrict sub (fun _ => g),qConst,weightedDelta ti (fun _ => g)] at a
      refine ⟨qNonneg fun j tj => (paid j tj).1,?_⟩
      rw [pos si,Rat.intCast_ofNat]
      have b := Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr small) nn
      rw [Rat.intCast_ofNat] at b
      grind
    simp [pairAt,si,qConst,I]
  have a := qMono (fun i ti => (row i ti).2)
  rw [←qRestrict sub (fun _ => g),qConst] at a
  have b := Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr small) nn
  rw [Rat.intCast_ofNat] at b
  have w := qNonneg (fun i ti => (row i ti).1)
  unfold tollAt
  constructor <;> apply canR (show (0:Rat)<2 by grind) <;>
    rw [Rat.div_mul_cancel (by grind)] <;> grind

theorem coupleFlow (sub : ∀ i, S i → T i) (small : size S ≤ 2)
    (nn : 0 ≤ g) (pf : ∀ i x, T i → 0 ≤ f i x)
    (sp : ∀ i, S i → P i)
    (focus : ∀ i, S i → concentrated P B R i (f i))
    (rate : ∀ i j, S i → S j → i≠j → lane G B R i j ≤ g) :
    0 ≤ tollAt T (flowCost G P B f) (pairAt S) ∧
    tollAt T (flowCost G P B f) (pairAt S) ≤ g := by
  apply coupleCap sub small nn
  intro i j si sj ne
  have p := sub i si
  have q := sub j sj
  refine ⟨flowNN pf p q,?_⟩
  exact Rat.le_trans (channelDouble (sp i si) (sp j sj) (fun x => pf i x p)
    (fun x => pf j x q) (focus i si) (focus j sj)) (rate i j si sj ne)

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.noCouple
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.coupleFlow
