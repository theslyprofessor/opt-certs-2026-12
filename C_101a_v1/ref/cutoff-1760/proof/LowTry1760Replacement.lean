/- Derived from Replacement.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760Residual

noncomputable section
open Classical Private617
namespace FixGraph.Front.Replacement
set_option maxHeartbeats 3200000
set_option maxRecDepth 60000

variable {V : Type} [Space V]

/-- Add one independent representative of each row in L to the set A.
Reflexivity of adjacency implies that these representatives lie outside A. -/
theorem addRows {G : Graph V} {A L : V → Prop} {r : Int}
    (bound : cap G (allV V) r)
    (sep : ∀ x y, A x → A y → G.adj x y → x=y)
    (f : V → V)
    (avoid : ∀ i, L i → ∀ x, A x → ¬G.adj (f i) x)
    (rows : ∀ i j, L i → L j → G.adj (f i) (f j) → i=j) :
    size A + size L ≤ r := by
  let U := fun x => A x ∨ ∃ i, L i ∧ x = f i
  have independent : ∀ x y, U x → U y → G.adj x y → x=y := by
    intro x y hx hy a
    rcases hx with hx | ⟨i,li,rfl⟩
    · rcases hy with hy | ⟨j,lj,rfl⟩
      · exact sep x y hx hy a
      · exact False.elim (avoid j lj x hx (G.sym a))
    · rcases hy with hy | ⟨j,lj,rfl⟩
      · exact False.elim (avoid i li y hy a)
      · exact congrArg f (rows i j li lj a)
  have count : size A + size L ≤ size U := by
    have q : sum (fun x => onS L (fun i => I (x = f i))) = size L := by
      rw [← onSum L (fun i x => I (x = f i))]
      simp only [sing,onConst,Int.mul_one]
    rw [← q]
    change sum (fun x => I (A x)) + _ ≤ sum (fun x => I (U x))
    rw [← add]
    apply mono
    intro x
    rw [onI]
    by_cases e : ∃ i, L i ∧ x = f i
    · have na : ¬A x := by
        obtain ⟨i,li,hx⟩ := e
        intro ax
        subst x
        exact avoid i li _ ax (G.refl _)
      rw [neg na, pos (show U x from Or.inr e), Int.zero_add]
      apply szLeOne
      intro i j hi hj
      apply rows i j hi.1 hj.1
      rw [← hi.2, ← hj.2]
      exact G.refl _
    · have no (i : V) : ¬(L i ∧ x = f i) := fun h => e ⟨i,h⟩
      have z : size (fun i => L i ∧ x = f i) = 0 := by
        unfold size
        rw [eq (fun i => neg (no i)), const, Int.mul_zero]
      have he : U x ↔ A x := ⟨fun h => h.elim id (fun p => False.elim (e p)), Or.inl⟩
      rw [z, Int.add_zero, he]
      exact Int.le_refl _
  exact Int.le_trans count (bound U (fun _ _ => trivial) independent)

/-- A frozen replacement is needed only at a light support.
Having at most one such support follows from this condition and L ⊆ P. -/
def Legal (G : Graph V) (P L W : V → Prop) (t : V → V) : Prop :=
  ∀ x i, W x → L i → G.adj x i → sole G P i (t x) ∧ ¬G.adj (t x) x

/-- A conflict of the replacement at x with y or with a replacement at a
different light row of y. A second replacement in the same row is ignored. -/
def Hit (G : Graph V) (L : V → Prop) (t : V → V) (x y : V) : Prop :=
  ∃ i, L i ∧ G.adj x i ∧
    (G.adj (t x) y ∨ ∃ j, L j ∧ G.adj y j ∧ i ≠ j ∧ G.adj (t x) (t y))

variable {G : Graph V} {P L W A : V → Prop} {t : V → V} {r : Int}

/-- Keep a pivot if unused. Otherwise use the frozen replacement of any
one selected vertex supported there. No designation is needed before A. -/
theorem liftFree (bound : cap G (allV V) r) (free : Free G (allV V) P)
    (subL : ∀ i, L i → P i) (legal : Legal G P L A t)
    (sep : ∀ x y, A x → A y → G.adj x y → x=y)
    (clean : ∀ x y, A x → A y → x ≠ y → ¬Hit G L t x y) :
    size A + size L ≤ r := by
  let S := fun i => ∃ x, A x ∧ G.adj x i
  let f := fun i => if h : S i then t (Classical.choose h) else i
  have choice (i : V) :
      (f i = i ∧ ¬S i) ∨ ∃ x, A x ∧ G.adj x i ∧ f i = t x := by
    by_cases h : S i
    · have w := Classical.choose_spec h
      exact Or.inr ⟨Classical.choose h,w.1,w.2,dif_pos h⟩
    · exact Or.inl ⟨dif_neg h,h⟩
  have privateRow (i : V) (li : L i) : sole G P i (f i) := by
    rcases choice i with ⟨e,_⟩ | ⟨x,ax,a,e⟩
    · rw [e]
      exact ⟨G.refl i,fun j pj edge => (free.sep i j (subL i li) pj edge).symm⟩
    · rw [e]
      exact (legal x i ax li a).1
  apply addRows bound sep f
  · intro i li y ay edge
    rcases choice i with ⟨e,h⟩ | ⟨x,ax,a,e⟩
    · rw [e] at edge
      exact h ⟨y,ay,G.sym edge⟩
    · rw [e] at edge
      by_cases h : x=y
      · subst y
        exact (legal x i ax li a).2 edge
      · exact clean x y ax ay h ⟨i,li,a,Or.inl edge⟩
  · intro i j li lj edge
    rcases choice i with ⟨e,_⟩ | ⟨x,ax,a,e⟩
    · rw [e] at edge
      exact (privateRow j lj).2 i (subL i li) (G.sym edge)
    rcases choice j with ⟨g,_⟩ | ⟨y,ay,b,g⟩
    · rw [g] at edge
      exact ((privateRow i li).2 j (subL j lj) edge).symm
    rw [e,g] at edge
    apply Classical.byContradiction
    intro ij
    have xy : x ≠ y := by
      intro same
      subst y
      exact ij (((legal x i ax li a).1.2 j (subL j lj) (legal x j ax lj b).1.1).symm)
    exact clean x y ax ay xy ⟨i,li,a,Or.inr ⟨j,lj,b,ij,edge⟩⟩

/-- Each pair may be marked in either direction. Already adjacent points
and repeated points never need to be marked. -/
def Covers (G : Graph V) (L W : V → Prop) (t : V → V) (D : V → V → Prop) : Prop :=
  ∀ x y, W x → W y → ¬G.adj x y → Hit G L t x y → D x y ∨ D y x

theorem frozenCap (bound : cap G (allV V) r) (free : Free G (allV V) P)
    (subL : ∀ i, L i → P i) (legal : Legal G P L W t)
    {D : V → V → Prop} (covers : Covers G L W t D) :
    cap (augmented G D) W (r-size L) := by
  intro A inside sep
  have base : ∀ x y, A x → A y → G.adj x y → x=y :=
    fun x y ax ay e => sep x y ax ay (Or.inl e)
  have clean : ∀ x y, A x → A y → x≠y → ¬Hit G L t x y := by
    intro x y ax ay ne hit
    have no : ¬G.adj x y := fun e => ne (base x y ax ay e)
    exact ne (sep x y ax ay (Or.inr (covers x y (inside x ax) (inside y ay) no hit)))
  have ok : Legal G P L A t := fun x i ax => legal x i (inside x ax)
  have h := liftFree bound free subL ok base clean
  omega

/-- The count supplied by Stop is exactly the complement of the cap
needed by residualTest. -/
theorem stoppedCap {R prev i : Nat} {u B : Rat} {v : Row}
    (st : Stop G P r R prev B v i u L)
    (bound : cap G (allV V) r) (free : Free G (allV V) P)
    (legal : Legal G P L W t) {D : V → V → Prop} (covers : Covers G L W t D) :
    cap (augmented G D) W ((v.n+i:Nat):Int) := by
  have h := frozenCap bound free st.sub legal covers
  rw [show r-size L = ((v.n+i:Nat):Int) from by have := st.count; omega] at h
  exact h

theorem stoppedExcess {r R prev i : Nat} {u B : Rat} {v : Row}
    (st : Stop G P (r:Int) R prev B v i u L)
    (test : residualTest G r v i u)
    (bound : cap G (allV V) (r:Int)) (free : Free G (allV V) P)
    (legal : Legal G P L W t) {D : V → V → Prop} (covers : Covers G L W t D) :
    let k := ((v.n+i:Nat):Int)
    let ρ := (r:Rat)⁻¹
    let d := ((size W-k*(r:Int):Int):Rat)*ρ
    d ≤ 1 →
    2*v.mult*((cost D W:Rat)*ρ*ρ) - (beta G W r k:Rat)*ρ*ρ ≤
      err v v.mult (1/(1760:Rat)) u k d →
    d < v.x := by
  exact test G W D (fun _ _ _ _ h => h) (stoppedCap st bound free legal covers)

end FixGraph.Front.Replacement

set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.liftFree
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.frozenCap
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.stoppedExcess
