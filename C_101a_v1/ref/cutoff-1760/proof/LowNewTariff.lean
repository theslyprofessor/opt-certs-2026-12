/- Derived from Tariff.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Adapted imports and estimates for the three-row argument in the 1,760 proof. -/
import LowNewRevenue
import RankRows
noncomputable section
open Classical
namespace FixGraph.Front.Route
set_option maxHeartbeats 4200000
set_option maxRecDepth 12000
variable {V : Type} [Space V]
variable {G : Graph V} {P : V → Prop} {r : Int}
variable {i j k x y : V} {π : V → V} {τ : V → V → Rat}

open Private617.Rank
def pairD (G : Graph V) (P : V → Prop) (r : Int) (τ : V → V → Rat) (π : V → V) : Charges V :=
  fun i j x y => charge G P r τ π i j x y ∧ ¬sole G P i x ∧ ¬sole G P i y

def pairP (G : Graph V) (P : V → Prop) (r : Int) (τ : V → V → Rat) (π : V → V) : Charges V :=
  fun i j x y => charge G P r τ π i j x y ∧ (sole G P i x ∨ sole G P i y)

theorem twist (v : charge G P r τ π i j x y) : charge G P r τ π i j y x :=
  ⟨v.2.1,v.1,fun e => v.2.2.1 (G.sym e), (symmetric _ _ _ _ _ _ _).trans v.2.2.2⟩

theorem twistD (v : pairD G P r τ π i j x y) : pairD G P r τ π i j y x :=
  ⟨twist v.1,v.2.2,v.2.1⟩

theorem twistP (v : pairP G P r τ π i j x y) : pairP G P r τ π i j y x :=
  ⟨twist v.1,v.2.symm⟩

theorem totalFees (G : Graph V) (P : V → Prop) (r : Int) (τ : V → V → Rat)
    (π : V → V) (i j : V) :
    N (pairD G P r τ π) i j + N (pairP G P r τ π) i j = fees G P r τ π i j := by
  unfold N fees; rw [←add]
  apply eq;intro x;symm;apply cutSize;intro y
  by_cases a : sole G P i x <;> by_cases b : sole G P i y <;> simp [pairD,pairP,I,a,b]

theorem permitted (F : Frame G P r) (M : cap G (allV V) r) (gate : Gates G P r τ)
    (w : cheapest G P π) (v : charge G P r τ π i j x y) : π x ≠ j ∧ π x = i := by
  have e : π x = i := v.1
  exact ⟨fun xj => (pay F M gate w v).2.1 (xj.symm.trans e),e⟩

def ceilingAt (G : Graph V) (P : V → Prop) (π : V → V) (i j : V) (X : Int) :=
  ∀ v, cell π i v → G.adj v j → size (misses G (sole G P i) v) ≤ X

theorem ceilingFromProduct (F : Frame G P r) (M : cap G (allV V) r)
    (w : cheapest G P π) (pj : P j) (ji : j ≠ i) {X : Int} (pos : 1 ≤ X)
    (safe : (r-size (sole G P i)-1)*(r-size (sole G P j)-1)+1 < X*X) :
    ceilingAt G P π i j X := by
  intro v vi vj;apply Classical.byContradiction;intro bad
  have s := minOwnerBound F M w vi pj ji vj (by omega)
  have u : X ≤ size (misses G (sole G P i) v)-1 := by omega
  have y := Int.mul_le_mul_of_nonneg_left u (show 0 ≤ X by omega)
  have z := Int.mul_le_mul_of_nonneg_right u (show 0 ≤ size (misses G (sole G P i) v)-1 by omega)
  omega

theorem incidence (F : Frame G P r) (M : cap G (allV V) r) (gate : Gates G P r τ)
    (w : cheapest G P π) (pi : P i) (vi : cell π i x) {X : Int}
    (nx : 0 ≤ X) (safe : ceilingAt G P π i j X) :
    (n (pairD G P r τ π) i j x ≤ size (extra G P π i) ∧ n (pairP G P r τ π) i j x ≤ X) ∨
    (n (pairD G P r τ π) i j x = 0 ∧ n (pairP G P r τ π) i j x ≤ size (extra G P π i)) := by
  by_cases a : sole G P i x
  · right
    constructor
    · unfold n size
      have v (y : V) : ¬pairD G P r τ π i j x y := fun q => q.2.1 a
      rw [eq (fun y => neg (v y)),const,Int.mul_zero]
    · apply sizeMono
      exact fun _ v => ⟨v.1.2.1,fun q => v.1.2.2.1 (F.rows i pi _ _ a q)⟩
  left
  refine ⟨sizeMono fun y s => ⟨s.1.2.1,s.2.2⟩,?_⟩
  by_cases b : G.adj x j
  · apply Int.le_trans _ (safe x vi b)
    exact sizeMono fun _ v => ⟨v.2.resolve_left a,v.1.2.2.1⟩
  have no (y : V) : ¬pairP G P r τ π i j x y := by
    intro s
    have u := pay F M gate w s.1
    exact u.2.1 ((s.2.resolve_left a).2 j u.1 (u.2.2.1.resolve_left b))
  unfold n size
  rw [eq (fun y => neg (no y)),const,Int.mul_zero]
  exact nx

theorem scaled (F : Frame G P r) (M : cap G (allV V) r) (gate : Gates G P r τ)
    (w : cheapest G P π) (pi : P i) (vi : cell π i x) {X : Int}
    (nx : 0 ≤ X) (safe : ceilingAt G P π i j X) {e B Y : Rat} (pe : 0 ≤ e)
    (bo : e*(size (extra G P π i):Rat) ≤ B) (bx : e*(X:Rat) ≤ Y) :
    (e*(n (pairD G P r τ π) i j x:Rat) ≤ B ∧ e*(n (pairP G P r τ π) i j x:Rat) ≤ Y) ∨
    ((n (pairD G P r τ π) i j x:Rat) = 0 ∧ e*(n (pairP G P r τ π) i j x:Rat) ≤ B) := by
  have tr {s t : Int} {b : Rat} (x : s ≤ t) (z : e*(t:Rat) ≤ b) : e*(s:Rat) ≤ b :=
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr x) pe) z
  rcases incidence F M gate w pi vi nx safe with ⟨d,p⟩|⟨d,p⟩
  · exact Or.inl ⟨tr d bo,tr p bx⟩
  · exact Or.inr ⟨by rw [d];rfl,tr p bo⟩

set_option pp.fullNames true in
#print axioms totalFees
set_option pp.fullNames true in
#print axioms scaled
end FixGraph.Front.Route
