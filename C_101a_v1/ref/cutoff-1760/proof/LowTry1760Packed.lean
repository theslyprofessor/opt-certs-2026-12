/- Derived from Packed.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760Portions
noncomputable section
open Classical
namespace FixGraph.Front.Replacement
set_option maxHeartbeats 3400000

variable {X J : Type} [Space X] [Space J]
variable {S : J → Prop} {C : J → X → Prop} {G F : Graph X}

def pool (S : J → Prop) (C : J → X → Prop) (x : X) := ∃ i, S i ∧ C i x
def separated (S : J → Prop) (C : J → X → Prop) :=
  ∀ i j x, S i → S j → C i x → C j x → i=j

theorem poolSplit (sep : separated S C) (g : X → Int) :
    onS (pool S C) g = onS S (fun i => onS (C i) g) := by
  have h (x : X) : size (fun i => S i ∧ C i x) = I (pool S C x) := by
    have up : size (fun i => S i ∧ C i x) ≤ 1 :=
      szLeOne fun i j a b => sep i j x a.1 b.1 a.2 b.2
    by_cases c : pool S C x
    · rw [pos c]
      obtain ⟨i,z,u⟩ := c
      have p := single (fun j => nn (S j ∧ C j x)) i
      rw [pos (show S i ∧ C i x from ⟨z,u⟩)] at p
      exact Int.le_antisymm up p
    · rw [neg c]
      have a (i : J) : ¬(S i ∧ C i x) := fun t => c ⟨i,t⟩
      unfold size
      rw [eq (fun i => neg (a i)),const,Int.mul_zero]
  unfold onS
  simp only [←mul]
  rw [swap (fun i x => I (S i) * (I (C i x) * g x))]
  apply eq
  intro x
  rw [←h x]
  unfold size
  rw [←mulR]
  exact eq fun i => by rw [both,Int.mul_assoc]

theorem poolSize (sep : separated S C) :
    size (pool S C) = onS S (fun i => size (C i)) := by
  simpa only [onConst,Int.mul_one] using poolSplit sep (fun _ => 1)

theorem poolPositive (sep : separated S C) {f : X → X → Int}
    (nnf : ∀ x y, 0 ≤ f x y) :
    onS S (fun i => onS (C i) (fun x => onS (C i) (f x))) ≤
    onS (pool S C) (fun x => onS (pool S C) (f x)) := by
  rw [poolSplit sep]
  apply onMono
  intro i h
  apply onMono
  intro x _
  apply mono
  intro y
  by_cases b : C i y
  · rw [pos b,pos (show pool S C y from ⟨i,h,b⟩)]
    exact Int.le_refl _
  · rw [neg b,Int.zero_mul]
    exact Int.mul_nonneg (nn _) (nnf x y)

theorem poolDelta (sep : separated S C) (extendsG : ∀ x y, G.adj x y → F.adj x y) :
    onS S (fun i => vol F (C i) - vol G (C i)) ≤
       vol F (pool S C) - vol G (pool S C) := by
  have h (x y : X) : 0 ≤ I (F.adj x y)-I (G.adj x y) := by
    by_cases e : G.adj x y
    · rw [pos e,pos (extendsG x y e)]
      omega
    · rw [neg e,Int.sub_zero]
      exact nn _
  have p := poolPositive sep (f:=fun x y => I (F.adj x y)-I (G.adj x y)) h
  simp only [onSub] at p
  rw [onSub]
  exact p

theorem poolBeta (sep : separated S C) (G : Graph X) (R : Int) :
    beta G (pool S C) R (size S) + onS S (fun i => (R-size (C i))*(R-size (C i))) ≤
      onS S (fun i => debt G (C i)) := by
  have v : onS S (fun i => vol G (C i)) ≤ vol G (pool S C) :=
    poolPositive sep (f:=fun x y => I (G.adj x y)) (fun _ _ => nn _)
  have id (i : J) : (R-size (C i))*(R-size (C i)) =
      R*R-2*R*size (C i)+(debt G (C i)+vol G (C i)) := by
    unfold debt
    grind
  rw [onEq (fun i _ => id i),onAdd,onSub,onAdd,onConst,onMul,←poolSize sep,beta]
  grind

end FixGraph.Front.Replacement
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.poolDelta
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.poolBeta
