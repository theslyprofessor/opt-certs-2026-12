/- Derived from CopyCap.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760Replacement
import LowNewCrossings

noncomputable section
open Classical
namespace FixGraph.Front.Replacement
set_option maxHeartbeats 3200000
set_option maxRecDepth 60000

variable {V U : Type} [Space V] [Space U]
variable {G : Graph V} {P L W : V → Prop} {r : Int}

/-- One light support at most, and at least one missed column there, are
enough for an actual frozen replacement map. No cost conclusion here. -/
theorem legalFromMisses
    (oneLight : ∀ x i j, W x → L i → L j → G.adj x i → G.adj x j → i=j)
    (openList : ∀ x i, W x → L i → G.adj x i →
       0 < size (misses G (sole G P i) x)) :
    ∃ t, Legal G P L W t := by
  let Good := fun x z => ∀ i, W x → L i → G.adj x i → sole G P i z ∧ ¬G.adj z x
  have possible (x : V) : ∃ z, Good x z := by
    by_cases u : ∃ i, W x ∧ L i ∧ G.adj x i
    · obtain ⟨i,w,l,a⟩ := u
      obtain ⟨z,p,q⟩ := someP (openList x i w l a)
      refine ⟨z,?_⟩
      intro j _ lj b
      rw [oneLight x j i w lj l b a]
      exact ⟨p,fun e => q (G.sym e)⟩
    · exact ⟨x,fun i w l a => False.elim (u ⟨i,w,l,a⟩)⟩
  exact ⟨fun x => Classical.choose (possible x), fun x => Classical.choose_spec (possible x)⟩

/-- Projecting a selected set along an injection cannot shrink it. Only
injectivity on the selected points is needed. -/
theorem projSize {A : U → Prop} {p : U → V}
    (inj : ∀ a b, A a → A b → p a = p b → a=b) :
    size A ≤ size (fun x => ∃ a, A a ∧ x = p a) := by
  have q : sum (fun x => onS A (fun a => I (x = p a))) = size A := by
    rw [← onSum A (fun a x => I (x = p a))]
    simp only [sing,onConst,Int.mul_one]
  rw [← q]
  apply mono
  intro x
  rw [onI]
  by_cases h : ∃ a, A a ∧ x = p a
  · rw [pos h]
    apply szLeOne
    intro a b u v
    exact inj a b u.1 v.1 (u.2.symm.trans v.2)
  · have no (a : U) : ¬(A a ∧ x = p a) := fun e => h ⟨a,e⟩
    rw [neg h]
    unfold size
    rw [eq (fun a => neg (no a)),const,Int.mul_zero]
    exact Int.le_refl _

/-- The base graph of copies. Copies of the same original are adjacent
because FixGraph.Graph uses closed adjacency. -/
def pull (G : Graph V) (p : U → V) : Graph U where
  adj a b := G.adj (p a) (p b)
  refl _ := G.refl _
  sym e := G.sym e

def copyHit (G : Graph V) (L : V → Prop) (p t : U → V) (a b : U) : Prop :=
  ∃ i, L i ∧ G.adj (p a) i ∧
    (G.adj (t a) (p b) ∨ ∃ j, L j ∧ G.adj (p b) j ∧ i ≠ j ∧ G.adj (t a) (t b))

/-- Each copy a carries an original p a and its own frozen choice t a.
This applies to arbitrary multiplicities and to the positive support of
a weighted graph. No common denominator or sampling lemma is required. -/
theorem copyCap (bound : cap G (allV V) r) (free : Free G (allV V) P)
    (subL : ∀ i, L i → P i) (S : U → Prop) (p t : U → V)
    (legal : ∀ a i, S a → L i → G.adj (p a) i →
      sole G P i (t a) ∧ ¬G.adj (t a) (p a)) :
    cap (augmented (pull G p) (copyHit G L p t)) S (r-size L) := by
  intro A inside sep
  have base : ∀ a b, A a → A b → G.adj (p a) (p b) → a=b :=
    fun a b ha hb e => sep a b ha hb (Or.inl e)
  have inj : ∀ a b, A a → A b → p a = p b → a=b := by
    intro a b ha hb eqn
    apply base a b ha hb
    rw [eqn]
    exact G.refl _
  let B := fun x => ∃ a, A a ∧ x = p a
  let u := fun x => if h : B x then t (Classical.choose h) else x
  have along (a : U) (ha : A a) : u (p a) = t a := by
    have h : B (p a) := ⟨a,ha,rfl⟩
    have q := Classical.choose_spec h
    have e := inj (Classical.choose h) a q.1 ha q.2.symm
    unfold u
    rw [dif_pos h,e]
  have ok : Legal G P L B u := by
    rintro x i ⟨a,ha,rfl⟩ li e
    rw [along a ha]
    exact legal a i (inside a ha) li e
  have projected : ∀ x y, B x → B y → G.adj x y → x=y := by
    rintro x y ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩ e
    exact congrArg p (base a b ha hb e)
  have clean : ∀ x y, B x → B y → x ≠ y → ¬Hit G L u x y := by
    rintro x y ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩ ne hit
    unfold Hit at hit
    rw [along a ha,along b hb] at hit
    have conflict : copyHit G L p t a b := hit
    exact ne (congrArg p (sep a b ha hb (Or.inr (Or.inl conflict))))
  have capB := liftFree bound free subL ok projected clean
  have sizeB : size A ≤ size B := projSize inj
  omega

end FixGraph.Front.Replacement

set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.legalFromMisses
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.copyCap
