/- Derived from BundleMean.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760WeightedRows
noncomputable section
open Classical
namespace FixGraph.Front.Replacement
set_option maxHeartbeats 3800000
set_option maxRecDepth 60000

variable {V J : Type} [Space V] [Space J]

def meanRow (p f : V → Rat) := rows (allV V) (fun x => p x * f x)

structure BundleLaw (p : V → Rat) : Prop where
  nn : ∀ x, 0 ≤ p x
  total : rows (allV V) p = 1

def singleLaw (x y : V) := (I (y=x):Rat)

theorem sampleSingle (x : V) : BundleLaw (singleLaw x) := by
  refine ⟨fun y => Rat.intCast_nonneg.mpr (nn _),?_⟩
  have a := weightedDelta (T:=allV V) (i:=x) trivial (fun _ => 1)
  unfold singleLaw
  simpa only [Rat.mul_one] using a

theorem meanSingle (x : V) (f : V → Rat) :
    meanRow (singleLaw x) f = f x :=
  weightedDelta (T:=allV V) (i:=x) trivial f

theorem meanConst {p : V → Rat} (law : BundleLaw p) (x : Rat) :
    meanRow p (fun _ => x) = x := by
  rw [meanRow,qRight,law.total,Rat.one_mul]

theorem BundleLaw.pick {p : V → Rat} (law : BundleLaw p) (f : V → Rat) :
    ∃ x, 0 < p x ∧ f x ≤ meanRow p f := by
  have active : ∃ x, 0 < p x := by
    apply Classical.byContradiction
    intro h
    have z : rows (allV V) p ≤ rows (allV V) (fun _ => 0) :=
      qMono fun x _ => by have l : ¬0 < p x := fun a => h ⟨x,a⟩; grind
    rw [law.total,qConst,Rat.mul_zero] at z
    grind
  obtain ⟨x,g⟩ := active
  let m := meanRow p f
  apply Classical.byContradiction
  intro bad
  have costly (a : V) (b : 0 < p a) : m < f a := by
    have h : ¬ f a ≤ m := fun t => bad ⟨a,b,t⟩
    grind
  let S := fun y => allV V y ∧ y≠x
  have e : rows S (fun y => p y*m) ≤ rows S (fun y => p y*f y) := by
    apply qMono
    intro y _
    by_cases k : 0 < p y
    · exact Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt (costly y k)) (law.nn y)
    · rw [show p y=0 by have := law.nn y; grind]
      grind
  have a := Rat.mul_pos g (show 0 < f x-m by have := costly x g; grind)
  have f₁ : rows (allV V) (fun y => p y*m) = m := meanConst law m
  have f₂ : rows (allV V) (fun y => p y*f y) = m := rfl
  rw [weightedDrop (T:=allV V) (i:=x) trivial] at f₁ f₂
  unfold S at e
  grind

theorem exchangeRows (S : J → Prop) (T : V → Prop) (f : J → V → Rat) :
    rows S (fun i => rows T (f i)) = rows T (fun x => rows S (fun i => f i x)) := by
  change racc S (fun i => rows T (f i)) Space.points =
    rows T (fun x => racc S (fun i => f i x) Space.points)
  induction (Space.points (V:=J)) with
  | nil => simp [racc,qConst]
  | cons i rest ih => simp only [racc,ih,qAdd,qMul]

theorem meanRows (p : V → Rat) (S : J → Prop) (f : V → J → Rat) :
    meanRow p (fun x => rows S (f x)) = rows S (fun i => meanRow p (fun x => f x i)) := by
  unfold meanRow
  rw [exchangeRows S (allV V) (fun i x => p x*f x i)]
  simp only [qMul]

theorem meanSwap (p q : V → Rat) (f : V → V → Rat) :
    meanRow p (fun x => meanRow q (f x)) = meanRow q (fun y => meanRow p (fun x => f x y)) := by
  unfold meanRow
  simp only [←qMul]
  rw [exchangeRows (allV V) (allV V) (fun x y => p x*(q y*f x y))]
  apply qEq
  intro y _
  apply qEq
  intro x _
  grind

end FixGraph.Front.Replacement
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.BundleLaw.pick
