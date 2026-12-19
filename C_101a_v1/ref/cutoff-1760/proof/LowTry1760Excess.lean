/- Derived from Excess.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760Marked
noncomputable section
open Classical
namespace FixGraph.Front
set_option maxHeartbeats 3200000
variable {V : Type} [Space V]
variable {G : Graph V} {P A B W : V → Prop} {r : Int} {i : V}

variable {C : Type} [Space C] {k : Int}

/-- Unnormalised excess. Divide by r² to get Φ(W)-k. -/
def beta (G : Graph V) (W : V → Prop) (r k : Int) :=
  2*r*size W - vol G W - k*r*r

def floorAt (r k d : Int) :=
  (r*(k+2)-3*k)*d-d*d-r*k*(k-1)

theorem addedVolume (G : Graph V) (W : V → Prop) (D : V → V → Prop) :
    vol (augmented G D) W ≤ vol G W + 2*cost D W := by
  have e : onS W (fun x => onS W (fun y => I (D y x))) = cost D W := by
    rw [onSwap];rfl
  rw [Int.two_mul,← Int.add_assoc]
  conv => rhs;rhs;rw [←e]
  unfold vol deg cost
  rw [←onAdd,←onAdd]
  apply onMono;intro x _
  rw [←onAdd,←onAdd]
  apply onMono;intro y _
  change I (G.adj x y ∨ D x y ∨ D y x) ≤ _
  by_cases p : G.adj x y <;> by_cases u : D x y <;> by_cases v : D y x <;>
    simp [I,p,u,v]

/-- The +d and -d bounds come from two different supporting lines.
Both hold even after deleting an arbitrary set of original edges. -/
theorem excessTop (W : V → Prop) (D : V → V → Prop) (hr : 2 ≤ r) (hk : 1 ≤ k)
    (p : cap (augmented G D) W k) :
    beta G W r k + (size W-k*r) ≤ 2*cost D W ∧
    beta G W r k - (size W-k*r) ≤ 2*cost D W := by
  have a := (turan _ _ r k (by omega) (by omega) p).1
  have b := (turan _ _ (r-1) k (by omega) (by omega) p).1
  have z := addedVolume G W D
  unfold bd at a b
  unfold beta
  constructor <;> grind

/-- The disjoint colour classes matter. The retained graph need only be a
subgraph on the vertices used in this application. -/
theorem excessBottom (c : V → V → C) (s : ∀ x y, c x y = c y x) (j : C)
    (W : V → Prop) (D : V → V → Prop) (hk : 1 ≤ k)
    (colors : num C = r) (caps : ∀ i, cap (layer c s i) (allV V) r)
    (subG : ∀ x y, W x → W y → G.adj x y → (layer c s j).adj x y)
    (p : cap (augmented G D) W k) :
    floorAt r k (size W-k*r) ≤ beta G W r k + k*cost D W := by
  have p' : cap (augmented (layer c s j) D) W k := by
    intro A u sep
    apply p A u;intro x y a b e
    exact sep x y a b (Or.imp_left (subG _ _ (u _ a) (u _ b)) e)
  have v : vol G W ≤ vol (layer c s j) W := by
    apply onMono;intro x a;apply onMono;intro y b
    by_cases z : G.adj x y
    · rw [pos z,pos (subG _ _ a b z)]
      exact Int.le_refl _
    rw [neg z];exact nn _
  have r0 := markedBound c s D W j hk colors caps p'
  unfold floorAt beta
  grind

end FixGraph.Front
set_option pp.fullNames true in
#print axioms FixGraph.Front.excessTop
set_option pp.fullNames true in
#print axioms FixGraph.Front.excessBottom
