/- Derived from FlowLone.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760TouchFlow
import LowTry1760FlowLayers
noncomputable section
open Classical Private617
namespace FixGraph.Front.Inversion
open FixGraph.Front.Replacement
set_option maxHeartbeats 5800000
set_option maxRecDepth 60000

variable {V : Type} [Space V] {G : Graph V} {P S T : V → Prop}
variable {B : V → V → Prop} {f : V → V → Rat} {m : V → Rat}
variable {d : Rat}

def thinning (S : V → Prop) (d : Rat) (m : V → Rat) (i : V) :=
  if S i then 0 else d*(1/m i)

omit [Space V] in
private theorem decomposeSpecial (S : V → Prop) (d : Rat) (m : V → Rat) (i j : V) :
    specialAt S d m i j =
      (I (S i):Rat)*thinning S d m j + (I (S j):Rat)*thinning S d m i := by
  by_cases c : i=j
  · subst j
    by_cases a : S i <;> simp [specialAt,thinning,I,a,Rat.add_zero]
  by_cases a : S i <;> by_cases b : S j <;>
    simp [specialAt,thinning,I,a,b,c,Rat.add_zero,Rat.zero_add]

theorem loneBill (sub : ∀ i, S i → T i) (F : V → V → Rat)
    (sym : ∀ i j, F i j=F j i) (d : Rat) (m : V → Rat) :
    tollAt T F (specialAt S d m) =
      rows S (fun i => rows T (fun j => thinning S d m j*F i j)) := by
  let g := fun i j => (I (S i):Rat)*(thinning S d m j*F i j)
  have pt (i j : V) : specialAt S d m i j * F i j = g i j+g j i := by
    rw [decomposeSpecial]
    unfold g
    rw [sym j i]
    grind
  have u : rows T (fun i => rows T (fun j => g j i)) =
      rows T (fun i => rows T (fun j => g i j)) := by rw [exchangeRows]
  have v : rows T (fun i => rows T (fun j => g i j)) =
      rows S (fun i => rows T (fun j => thinning S d m j*F i j)) := by
    unfold g
    simp only [qMul]
    exact (qRestrict sub _).symm
  have e (x : Rat) : (x+x)/2=x := by
    have k : (x+x)/2*2=x+x := Rat.div_mul_cancel (by grind)
    grind
  unfold tollAt
  simp only [pt,qAdd]
  rw [u,v,e]

def ordinaryMask (S : V → Prop) (i : V) : Rat := if S i then 0 else 1

omit [Space V] in
theorem thinningBounds (pd : 0 < d)
    (room : ∀ i, T i → ¬S i → d ≤ m i)
    {i : V} (a : T i) : 0 ≤ thinning S d m i ∧ thinning S d m i ≤ ordinaryMask S i := by
  by_cases b : S i
  · rw [thinning,ordinaryMask,if_pos b,if_pos b]
    exact ⟨Rat.le_refl,Rat.le_refl⟩
  have l := room i a b
  have p : 0 < m i := by grind
  have nn : 0 < 1/m i := by
    rw [Rat.div_def,Rat.one_mul]
    exact Rat.inv_pos.mpr p
  rw [thinning,ordinaryMask,if_neg b,if_neg b]
  refine ⟨Rat.le_of_lt (Rat.mul_pos pd nn),?_⟩
  apply canR p
  rw [Rat.mul_assoc,Rat.div_mul_cancel (by grind)]
  grind

theorem specialFlow (G : Graph V) (P : V → Prop) (B : V → V → Prop)
    (sub : ∀ i, S i → T i) (pd : 0 < d)
    (room : ∀ i, T i → ¬S i → d ≤ m i)
    (pf : ∀ i x, T i → 0 ≤ f i x) :
    0 ≤ tollAt T (flowCost G P B f) (specialAt S d m) ∧
    tollAt T (flowCost G P B f) (specialAt S d m) ≤
       rows S (fun i => channel G P B (f i) (columns T (ordinaryMask S) f)) := by
  have sym (i j : V) : flowCost G P B f i j = flowCost G P B f j i :=
    channelSym G P B _ _
  rw [loneBill sub _ sym]
  constructor
  · exact qNonneg fun i hi => qNonneg fun j hj =>
      Rat.mul_nonneg (thinningBounds pd room hj).1 (flowNN pf (sub i hi) hj)
  apply qMono
  intro i hi
  rw [←channelRight]
  apply qMono
  intro j hj
  exact Rat.mul_le_mul_of_nonneg_right (thinningBounds pd room hj).2
    (flowNN pf (sub i hi) hj)

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.loneBill
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.specialFlow
