/- Derived from Route.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Adapted imports and estimates for the three-row argument in the 1,760 proof. -/
import LowNewTrade
import LowNewSeed
noncomputable section
open Classical
namespace FixGraph.Front.Route
set_option maxHeartbeats 4200000
set_option maxRecDepth 12000
variable {V : Type} [Space V]
variable {G : Graph V} {P : V → Prop} {r : Int}
variable {i j k x y : V} {π : V → V} {τ : V → V → Rat}

/-- A row's endpoint score at a pair, before division by r−1. -/
def gain (G : Graph V) (P : V → Prop) (r : Int) (j x y : V) : Int :=
  2*(r-1)-size (misses G (sole G P j) x)-size (misses G (sole G P j) y)
def top (G : Graph V) (P : V → Prop) (r : Int) (j : V) : Int :=
  2*(r-1)-size (sole G P j)
def slack (G : Graph V) (P : V → Prop) (r : Int) (j k : V) : Int :=
  r-1+(r-size (sole G P j)-1)*(r-size (sole G P k)-1)

structure Gates (G : Graph V) (P : V → Prop) (r : Int) (τ : V → V → Rat) : Prop where
  capScore : ∀ i, P i → ∀ j, P j → j ≠ i → τ i j ≤ (top G P r j : Rat)
  sepScore : ∀ i, P i → ∀ j, P j → j ≠ i → ∀ k, P k → k ≠ i → j ≠ k →
    (slack G P r j k : Rat) ≤ ((top G P r j : Rat)-τ i j)*((top G P r k : Rat)-τ i k)

def cheapest (G : Graph V) (P : V → Prop) (π : V → V) : Prop :=
  ∀ x, P (π x) ∧ G.adj x (π x) ∧
    ∀ j, P j → G.adj x j →
      size (misses G (sole G P (π x)) x) ≤ size (misses G (sole G P j) x)

theorem allocate (F : Frame G P r) :
    ∃ π, cheapest G P π := by
  have w (v : V) : ∃ j, P j ∧ G.adj v j := by
    have d := F.cover12 v
    rw [degSize] at d
    exact someP (show 0 < size (fun j => P j ∧ G.adj v j) by omega)
  have q (v : V) := minOn (P:=fun j => P j ∧ G.adj v j)
    (fun j => size (misses G (sole G P j) v)) (w v)
  refine ⟨fun v => choose (q v),fun v => ?_⟩
  have a := choose_spec (q v)
  exact ⟨a.1.1,a.1.2,fun j pj adj => a.2 j ⟨pj,adj⟩⟩

theorem minOwnerBound (F : Frame G P r) (M : cap G (allV V) r)
    (w : cheapest G P π) (e : cell π i x) (pj : P j) (ji : j≠i)
    (xj : G.adj x j) (large : 1 ≤ size (misses G (sole G P i) x)) :
    (size (misses G (sole G P i) x)-1)*(size (misses G (sole G P i) x)-1) ≤
      (r-size (sole G P i)-1)*(r-size (sole G P j)-1)+1 := by
  change π x=i at e
  subst i
  have b := (missedProduct F M (w x).1 pj (Ne.symm ji) (w x).2.1 xj).2
  have a := Int.mul_le_mul_of_nonneg_left (Int.sub_le_sub_right ((w x).2.2 j pj xj) 1)
    (show 0 ≤ size (misses G (sole G P (π x)) x)-1 by omega)
  exact Int.le_trans a b

theorem scoreLower (G : Graph V) (P : V → Prop) (r : Int) (j x y : V) :
    top G P r j - gain G P r j x y ≤ size (commonMiss G P x y j) := by
  let A := sole G P j
  have v : size (misses G A x) + size (misses G A y) ≤
      size A + size (fun z => A z ∧ ¬ G.adj x z ∧ ¬ G.adj y z) := by
    unfold size;rw [←add,←add];apply mono;intro z
    by_cases a : A z <;> by_cases f : G.adj x z <;> by_cases g : G.adj y z <;>
      simp [misses,I,a,f,g]
  unfold A at v
  unfold top gain commonMiss
  omega

theorem strongScore (F : Frame G P r) (M : cap G (allV V) r)
    (pi : P i) (pj : P j) (ji : j ≠ i) (xy : ¬G.adj x y)
    (sx : ∀ v, P v → G.adj x v → v=i ∨ v=j)
    (sy : ∀ v, P v → G.adj y v → v=i ∨ v=j) :
    top G P r j ≤ gain G P r j x y := by
  apply Classical.byContradiction;intro no
  have := scoreLower G P r j x y
  exact xy (trade F M pi pj ji pj ji sx sy (fun _ => by omega) (fun e => False.elim (e rfl)))

def pass (G : Graph V) (P : V → Prop) (r : Int) (τ : V → V → Rat) (i x y j : V) :=
  P j ∧ j≠i ∧ (G.adj x j ∨ G.adj y j) ∧ τ i j ≤ (gain G P r j x y : Rat) ∧
     (sole G P i x ∨ sole G P i y → top G P r j ≤ gain G P r j x y)

theorem eligible (F : Frame G P r) (M : cap G (allV V) r)
    (gate : Gates G P r τ) (pi : P i)
    (pj : P j) (ji : j ≠ i) (pk : P k) (ki : k ≠ i) (xy : ¬G.adj x y)
    (sx : ∀ v, P v → G.adj x v → v=i ∨ v=j)
    (sy : ∀ v, P v → G.adj y v → v=i ∨ v=k) :
    τ i j ≤ (gain G P r j x y : Rat) ∨ τ i k ≤ (gain G P r k x y : Rat) := by
  by_cases jk : j=k
  · subst k
    exact Or.inl (Rat.le_trans (gate.capScore i pi j pj ji)
      (Rat.intCast_le_intCast.mpr (strongScore F M pi pj ji xy sx sy)))
  apply Classical.byContradiction; intro no
  have jj : (top G P r j : Rat) - τ i j < (size (commonMiss G P x y j) : Rat) := by
    have s := Rat.intCast_le_intCast.mpr (scoreLower G P r j x y)
    rw [Rat.intCast_sub] at s
    grind
  have kk : (top G P r k : Rat) - τ i k < (size (commonMiss G P x y k) : Rat) := by
    have s := Rat.intCast_le_intCast.mpr (scoreLower G P r k x y)
    rw [Rat.intCast_sub] at s
    grind
  have nj := gate.capScore i pi j pj ji
  have nk := gate.capScore i pi k pk ki
  have s := gate.sepScore i pi j pj ji k pk ki jk
  apply xy
  refine trade F M pi pj ji pk ki sx sy (fun e => False.elim (jk e)) (fun _ => ?_)
  change slack G P r j k < _
  apply Rat.intCast_lt_intCast.mp
  rw [Rat.intCast_mul]
  have a := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt jj)
    (show (0:Rat) ≤ (top G P r k : Rat) - τ i k by grind)
  have b := Rat.mul_lt_mul_of_pos_left kk (show 0 < (size (commonMiss G P x y j):Rat) by grind)
  grind

theorem hop (F : Frame G P r) (pi : P i) (xi : G.adj x i) (no : ¬sole G P i x) :
    ∃ j, P j ∧ j≠i ∧ DoubleAt G P i j x := by
  apply Classical.byContradiction; intro z
  apply no
  refine ⟨xi,fun j pj xj => ?_⟩
  apply Classical.byContradiction; intro ji
  exact z ⟨j,pj,ji,twoNeighbours F pi pj (Ne.symm ji) xi xj⟩

theorem available (F : Frame G P r) (M : cap G (allV V) r)
    (gate : Gates G P r τ) (pi : P i) (xi : G.adj x i) (yi : G.adj y i) (xy : ¬G.adj x y) :
    ∃ j, pass G P r τ i x y j := by
  by_cases px : sole G P i x
  · obtain ⟨j,pj,ji,z⟩ := hop F pi yi (fun py => xy (F.rows i pi x y px py))
    have g := strongScore F M pi pj ji xy (fun v pv h => Or.inl (px.2 v pv h)) z.2.2
    exact ⟨j,pj,ji,Or.inr z.2.1,
      Rat.le_trans (gate.capScore i pi j pj ji) (Rat.intCast_le_intCast.mpr g),fun _ => g⟩
  obtain ⟨j,pj,ji,z⟩ := hop F pi xi px
  by_cases py : sole G P i y
  · have g := strongScore F M pi pj ji xy z.2.2 (fun v pv h => Or.inl (py.2 v pv h))
    exact ⟨j,pj,ji,Or.inl z.2.1,
      Rat.le_trans (gate.capScore i pi j pj ji) (Rat.intCast_le_intCast.mpr g),fun _ => g⟩
  obtain ⟨k,pk,ki,v⟩ := hop F pi yi py
  rcases eligible F M gate pi pj ji pk ki xy z.2.2 v.2.2 with gj|gk
  · exact ⟨j,pj,ji,Or.inl z.2.1,gj,fun q => False.elim (q.elim px py)⟩
  · exact ⟨k,pk,ki,Or.inr v.2.1,gk,fun q => False.elim (q.elim px py)⟩

def pick (fallback : V) (A : V → Prop) : V :=
  if e : ∃ j, A j then choose e else fallback

def dest (G : Graph V) (P : V → Prop) (r : Int) (τ : V → V → Rat) (i x y : V) : V :=
  pick i (pass G P r τ i x y)

theorem symmetric (G : Graph V) (P : V → Prop) (r : Int) (τ : V → V → Rat) (i x y : V) :
    dest G P r τ i x y = dest G P r τ i y x := by
  have a : pass G P r τ i x y = pass G P r τ i y x := by
    funext j
    have g : gain G P r j x y = gain G P r j y x := by unfold gain;omega
    unfold pass;rw [g]; apply propext;grind
  unfold dest;rw [a]

def charge (G : Graph V) (P : V → Prop) (r : Int) (τ : V → V → Rat)
    (π : V → V) (i j x y : V) :=
  cell π i x ∧ cell π i y ∧ ¬G.adj x y ∧ dest G P r τ i x y = j

theorem pay (F : Frame G P r) (M : cap G (allV V) r) (gate : Gates G P r τ)
    (w : cheapest G P π) (a : charge G P r τ π i j x y) : pass G P r τ i x y j := by
  have h := w x
  have k := w y
  rw [show π x=i from a.1] at h
  rw [show π y=i from a.2.1] at k
  have q := available F M gate h.1 h.2.1 k.2.1 a.2.2.1
  rw [←a.2.2.2]
  unfold dest pick; rw [dif_pos q]; exact choose_spec q

set_option pp.fullNames true in
#print axioms allocate
set_option pp.fullNames true in
#print axioms minOwnerBound
set_option pp.fullNames true in
#print axioms symmetric
set_option pp.fullNames true in
#print axioms pay
end FixGraph.Front.Route
