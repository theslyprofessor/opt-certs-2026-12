/- Derived from LightSplit.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760TouchCount
noncomputable section
open Classical Private617
namespace FixGraph.Front.Inversion
open FixGraph.Front.Replacement
set_option maxHeartbeats 4500000
set_option maxRecDepth 60000

variable {V : Type} [Space V] {G : Graph V}
variable {P L S A D : V → Prop} {M w : V → Rat}
variable {R j a : Rat} {r : Int}

def restLights (L S : V → Prop) (i : V) := L i ∧ ¬S i

theorem restEq (sub : ∀ i, S i → L i) (f : V → Rat) :
    rows L f = rows (restLights L S) f + rows S f := by
  apply weightedCut
  intro i
  by_cases si : S i
  · simp [restLights,si,sub i si,I]
  simp [restLights,si,I]

theorem specialSplit (sub : ∀ i, S i → L i) (hs : size S ≤ 2) :
    ∃ A D, (∀ i, A i → S i) ∧ (∀ i, D i → S i) ∧
      size A ≤ 1 ∧ size D ≤ 1 ∧ (size S ≤ 1 → ∀ i, ¬D i) ∧
      ∀ f : V → Rat, rows L f=rows (restLights L S) f+rows A f+rows D f := by
  by_cases one : size S ≤ 1
  · let D := fun _ : V => False
    have nd : ∀ i, ¬D i := by intro i h; exact h
    refine ⟨S,D,fun _ a => a,fun i p => (nd i p).elim,one,?_,fun _ => nd,?_⟩
    · simp [D,size,I,const]
    intro f
    rw [weightedZero nd,restEq sub,Rat.add_zero]
  obtain ⟨u,su⟩ := someP (P:=S) (by omega)
  let D := fun i => S i ∧ i≠u
  have k := cutSize (dropPoint S u su)
  rw [show size (fun x => x=u)=1 from sing u] at k
  refine ⟨fun i => i=u,D,fun _ a => a.symm ▸ su,fun _ p => p.1,?_,?_,
    fun a => (one a).elim,?_⟩
  · rw [show size (fun x => x=u)=1 from sing u]; omega
  · unfold D; omega
  intro f
  rw [restEq sub,weightedDrop su,weightedOne]
  unfold D
  grind

theorem smallRows (sub : ∀ i, A i → L i)
    (nn : ∀ i, L i → 0 ≤ M i) : rows A M ≤ rows L M := by
  rw [qRestrict sub]
  apply qMono
  intro i li
  by_cases ai : A i
  · rw [pos ai,Rat.intCast_ofNat,Rat.one_mul]
    exact Rat.le_refl
  rw [neg ai,Rat.intCast_zero,Rat.zero_mul]
  exact nn i li

theorem deficitForm (G : Graph V) (P L : V → Prop) (r : Int) (w : V → Rat) (R : Rat) :
    deficit G P L r w*R = rows L (fun i => w i*shortBy (sole G P i) r R) := by
  unfold deficit
  rw [←qRight]
  exact qEq fun _ _ => Rat.mul_assoc _ _ _

theorem oneSlot (pa : 0 ≤ a) (pj : 0 ≤ j) (n : size A ≤ 1)
    (short : ∀ i, A i → 0 ≤ shortBy (sole G P i) r R ∧ shortBy (sole G P i) r R ≤ a)
    (wj : ∀ i, A i → w i=j) :
    (0 ≤ rows A w ∧ rows A w ≤ j) ∧
    (0 ≤ deficit G P A r w*R ∧ deficit G P A r w*R ≤ j*a) := by
  rw [deficitForm]
  refine ⟨⟨qNonneg ?_,oneOrZero n pj ?_⟩,qNonneg ?_,
    oneOrZero n (Rat.mul_nonneg pj pa) ?_⟩
  · intro i ai; rw [wj i ai]; exact pj
  · intro i ai; rw [wj i ai]; exact Rat.le_refl
  · intro i ai; rw [wj i ai]; exact Rat.mul_nonneg pj (short i ai).1
  intro i ai
  rw [wj i ai]
  exact Rat.mul_le_mul_of_nonneg_left (short i ai).2 pj

theorem cappedLand {Q land total cap : Rat}
    (pa : 0 ≤ a) (pc : 0 ≤ cap)
    (sub : ∀ i, A i → L i)
    (short : ∀ i, L i → 0 ≤ shortBy (sole G P i) r R ∧ shortBy (sole G P i) r R ≤ a)
    (nn : ∀ i, L i → 0 ≤ M i ∧ M i ≤ cap)
    (weight : ∀ i, A i → w i=M i)
    (sum : rows L M ≤ Q)
    (raw : rows L (fun i => shortBy (sole G P i) r R) ≤ total)
    (bill : min (a*Q) (cap*total) ≤ land) :
    (0 ≤ rows A w ∧ rows A w ≤ Q) ∧
    (0 ≤ deficit G P A r w*R ∧ deficit G P A r w*R ≤ land) := by
  have nt : ∀ i, L i → 0 ≤ M i := fun i li => (nn i li).1
  have width := Rat.le_trans (smallRows sub nt) sum
  have shortA := Rat.le_trans (smallRows sub (fun i li => (short i li).1)) raw
  rw [qEq weight,deficitForm]
  refine ⟨⟨qNonneg (fun i ai => nt i (sub i ai)),width⟩,qNonneg ?_,Rat.le_trans ?_ bill⟩
  · intro i ai; rw [weight i ai]
    exact Rat.mul_nonneg (nt i (sub i ai)) (short i (sub i ai)).1
  apply leMinCaps
  · apply Rat.le_trans _ (Rat.mul_le_mul_of_nonneg_left width pa)
    rw [←qMul]
    apply qMono
    intro i ai
    rw [weight i ai,Rat.mul_comm a]
    exact Rat.mul_le_mul_of_nonneg_left (short i (sub i ai)).2 (nt i (sub i ai))
  apply Rat.le_trans _ (Rat.mul_le_mul_of_nonneg_left shortA pc)
  rw [←qMul]
  apply qMono
  intro i ai
  rw [weight i ai]
  exact Rat.mul_le_mul_of_nonneg_right (nn i (sub i ai)).2 (short i (sub i ai)).1

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.specialSplit
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.cappedLand
