/- Derived from LoadPrice.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import Aggregate
import LowTry1760Freeze

noncomputable section
open Classical Private617
namespace FixGraph.Front.Replacement
set_option maxHeartbeats 3200000
set_option maxRecDepth 60000

variable {V U : Type} [Space V] [Space U]
variable {G : Graph V} {P L W : V → Prop}

/-- Column z is called only by a supported original. Dummy choices of
unsupported originals do not contribute to any load. -/
def useColumn (G : Graph V) (L W : V → Prop) (σ : V → U → V) (x : V) (a : U) (z : V) :=
  I (W x ∧ (∃ i, L i ∧ G.adj x i) ∧ σ x a = z)

def original (W : V → Prop) (_law : V → U → V) (x : V) (_a : U) (z : V) :=
  I (W x ∧ x=z)

/-- Price contacts between light columns only in distinct private rows. -/
def rowEdge (G : Graph V) (P L : V → Prop) (z w : V) :=
  G.adj z w ∧ ∃ i j, L i ∧ L j ∧ i ≠ j ∧ sole G P i z ∧ sole G P j w

omit [Space V] in
theorem rowSym (G : Graph V) (P L : V → Prop) (z w : V) :
    rowEdge G P L z w → rowEdge G P L w z := by
  rintro ⟨e,i,j,li,lj,ne,a,b⟩
  exact ⟨G.sym e,j,i,lj,li,Ne.symm ne,b,a⟩

/-- Twice the column bound, in units of the square of the common denominator. -/
def twiceT (G : Graph V) (P L W : V → Prop) (n : Int) (m : V → Int) :=
  2 * contact G.adj m (fun z => n * I (W z)) + contact (rowEdge G P L) m m

theorem originalTotal (W : V → Prop) (σ : V → U → V) :
    totals (original W σ) = fun z => num U * I (W z) := by
  funext z
  have h : sum (fun x => I (W x ∧ x=z)) = onS (fun x => x=z) (fun x => I (W x)) := by
    apply eq
    intro x
    rw [both,Int.mul_comm]
  simp only [totals,original,const,mul,h,onOne]

omit [Space U] in
theorem hitPays {σ : V → U → V} (legal : ∀ a, Legal G P L W (fun x => σ x a))
    {x y : V} {a b : U} {t : V → V} (wx : W x) (wy : W y)
    (tx : t x = σ x a) (ty : t y = σ y b) (h : Hit G L t x y) :
    let R := useColumn G L W σ
    1 ≤ contact G.adj (R x a) (original W σ y b) ∨
    1 ≤ contact (rowEdge G P L) (R x a) (R y b) := by
  intro R
  obtain ⟨i,li,u,e⟩ := h
  have first : R x a (σ x a) = 1 :=
    pos (show W x ∧ (∃ i, L i ∧ G.adj x i) ∧ σ x a = σ x a from ⟨wx,⟨i,li,u⟩,rfl⟩)
  have n₁ : ∀ z, 0 ≤ R x a z := fun _ => nn _
  rcases e with e | ⟨j,lj,v,ij,edge⟩
  · have n₂ : ∀ z, 0 ≤ original W σ y b z := fun _ => nn _
    have second : original W σ y b y = 1 := pos (show W y ∧ y=y from ⟨wy,rfl⟩)
    rw [tx] at e
    exact Or.inl (contactOne n₁ n₂ first second e)
  · have n₂ : ∀ z, 0 ≤ R y b z := fun _ => nn _
    have second : R y b (σ y b) = 1 :=
      pos (show W y ∧ (∃ j, L j ∧ G.adj y j) ∧ σ y b = σ y b from ⟨wy,⟨j,lj,v⟩,rfl⟩)
    rw [tx,ty] at edge
    have pair : rowEdge G P L (σ x a) (σ y b) :=
      ⟨edge,i,j,li,lj,ij,(legal a x i wx li u).1,(legal b y j wy lj v).1⟩
    exact Or.inr (contactOne n₁ n₂ first second pair)

omit [Space U] in
theorem billPays {σ : V → U → V} (legal : ∀ a, Legal G P L W (fun x => σ x a))
    (x y : V) (a b : U) :
    let R := useColumn G L W σ
    let H := original W σ
    bill G L W x y (σ x a) (σ y b) ≤
      contact G.adj (R x a) (H y b) + contact G.adj (R y b) (H x a) +
      contact (rowEdge G P L) (R x a) (R y b) := by
  intro R H
  let t := fun z => if z=x then σ x a else σ y b
  have nr (v : V) (w : U) (z : V) : 0 ≤ R v w z := nn _
  have nh (v : V) (w : U) (z : V) : 0 ≤ H v w z := nn _
  have n₁ := contactNonnegative G.adj (nr x a) (nh y b)
  have n₂ := contactNonnegative G.adj (nr y b) (nh x a)
  have n₃ := contactNonnegative (rowEdge G P L) (nr x a) (nr y b)
  unfold bill
  rw [←both,←both]
  by_cases h : W x ∧ W y ∧ fresh G L t x y
  · rw [pos h]
    have ne : y ≠ x := by intro e;subst y;exact h.2.2.1 (G.refl x)
    have tx : t x = σ x a := by simp [t]
    have ty : t y = σ y b := by simp [t,ne]
    rcases h.2.2.2 with e|e
    · rcases hitPays legal h.1 h.2.1 tx ty e with g|g
      · change 1 ≤ contact G.adj (R x a) (H y b) at g
        omega
      · change 1 ≤ contact (rowEdge G P L) (R x a) (R y b) at g
        omega
    · rcases hitPays legal h.2.1 h.1 ty tx e with g|g
      · change 1 ≤ contact G.adj (R y b) (H x a) at g
        omega
      · rw [contactSym (rowSym G P L)] at g
        change 1 ≤ contact (rowEdge G P L) (R x a) (R y b) at g
        omega
  · rw [neg h]
    omega

theorem actualLoad (G : Graph V) (L W : V → Prop) (σ : V → U → V) (z : V) :
    0 ≤ totals (useColumn G L W σ) z :=
  nonneg fun _ => nonneg fun _ => nn _

/-- Every caller is counted in full. Additional pairs that cannot be
chosen together only increase this upper bound. -/
theorem scoreBound {σ : V → U → V} (legal : ∀ a, Legal G P L W (fun x => σ x a))
    {m : V → Int}
    (loads : ∀ z, totals (useColumn G L W σ) z ≤ m z) :
    score (bill G L W) σ ≤ twiceT G P L W (num U) m := by
  let A := useColumn G L W σ
  let B := original W σ
  have h : score (bill G L W) σ ≤
      sum (fun x => sum (fun y => sum (fun a => sum (fun b =>
        contact G.adj (A x a) (B y b) + contact G.adj (A y b) (B x a) +
        contact (rowEdge G P L) (A x a) (A y b))))) :=
    mono fun x => mono fun y => mono fun a => mono fun b => billPays legal x y a b
  simp only [add] at h
  rw [aggregate G.adj A B,aggregateFlip G.adj A B,aggregate (rowEdge G P L) A A] at h
  have nb : ∀ z, 0 ≤ totals B z := fun _ => nonneg fun _ => nonneg fun _ => nn _
  have na : ∀ z, 0 ≤ totals A z := actualLoad G L W σ
  have t₁ := contactMono G.adj na nb loads (fun z => Int.le_refl (totals B z))
  have t₂ := contactMono (rowEdge G P L) na na loads loads
  have o : totals B = fun z => num U * I (W z) := originalTotal W σ
  rw [o] at h t₁
  unfold twiceT
  omega

end FixGraph.Front.Replacement

set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.scoreBound
