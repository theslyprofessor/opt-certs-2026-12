/- Derived from ConstructW.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760HeavyResidual
import LowTry1760TrimRank

noncomputable section
open Classical Private617
namespace FixGraph.Front.Inversion
open FixGraph.Front.Replacement
set_option maxHeartbeats 3600000
set_option maxRecDepth 60000

variable {V : Type} [Space V]
variable {G : Graph V} {P L W : V → Prop} {r : Int} {i x : V}

/-- Two distinct light supports. -/
def twice (G : Graph V) (L : V → Prop) (x : V) :=
  ∃ i j, L i ∧ L j ∧ i ≠ j ∧ G.adj x i ∧ G.adj x j

def width (G : Graph V) (P : V → Prop) (i x : V) :=
  size (misses G (sole G P i) x)

/-- Unnormalized list-length threshold, counting only outsiders. -/
def closeTo (G : Graph V) (P : V → Prop) (i : V) (z : Rat) (x : V) :=
  ¬sole G P i x ∧ (width G P i x : Rat) ≤ z

def eligible (G : Graph V) (P L : V → Prop) (f : V → V) (z : Rat) (i x : V) :=
  deg G P x = 2 ∧ G.adj x i ∧ (twice G L x → f x=i) ∧ (width G P i x : Rat) ≤ z

/-- W is the actual complement, A i is a set of assigned doubles.
Both thresholds are lengths in points. -/
structure Removed (G : Graph V) (P L W : V → Prop) (A : V → V → Prop)
    (k : V → Int) (w z : Rat) : Prop where
  sub : ∀ i, L i → P i
  exactW : ∀ x, W x ↔ ¬ ∃ i, L i ∧ (sole G P i x ∨ A i x)
  heavy : HasHeavy G P L W
  assigned : ∀ i x, L i → A i x →
       deg G P x = 2 ∧ G.adj x i ∧ (width G P i x : Rat) ≤ z
  unique : ∀ i j x, L i → L j → A i x → A j x → i=j
  limit : ∀ i, L i → size (A i) ≤ k i
  wide : ∀ i x, L i → W x → G.adj x i → w < (width G P i x : Rat)
  earlier : ∀ i x, L i → W x → G.adj x i → (width G P i x : Rat) ≤ z →
    size (A i) = k i ∧ ∀ y, A i y → width G P i y ≤ width G P i x

theorem notSole (d : deg G P x = 2) (i : V) : ¬sole G P i x := by
  intro p
  have b : size (fun j => P j ∧ G.adj x j) ≤ 1 :=
    szLeOne fun j k a b => (p.2 j a.1 a.2).trans (p.2 k b.1 b.2).symm
  rw [degSize] at d
  omega

theorem constructW (frame : Frame G P r) (subL : ∀ i, L i → P i)
    (k : V → Int) (nonnegK : ∀ i, 0 ≤ k i)
    {w z : Rat} (wz : w ≤ z)
    (short : ∀ x, twice G L x → ∃ i, L i ∧ G.adj x i ∧ (width G P i x : Rat) ≤ w)
    (room : ∀ i, L i → size (closeTo G P i w) ≤ k i) :
    ∃ W A, Removed G P L W A k w z := by
  have pick (x : V) : ∃ i, twice G L x → L i ∧ G.adj x i ∧ (width G P i x : Rat) ≤ w := by
    by_cases d : twice G L x
    · obtain ⟨i,a⟩ := short x d
      exact ⟨i,fun _ => a⟩
    · exact ⟨x,fun e => False.elim (d e)⟩
  let f := fun x => choose (pick x)
  have owner (x : V) (d : twice G L x) :
      L (f x) ∧ G.adj x (f x) ∧ (width G P (f x) x : Rat) ≤ w :=
    choose_spec (pick x) d
  let S := eligible G P L f z
  let A := fun i => choose (trimRank (S i) (width G P i) (k i) (nonnegK i))
  have sel (i : V) : Trimmed (S i) (A i) (width G P i) (k i) :=
    choose_spec (trimRank (S i) (width G P i) (k i) (nonnegK i))
  have kept (i x : V) (li : L i) (s : S i x) (u : (width G P i x : Rat) ≤ w) : A i x := by
    apply noShortLoss (sel i) (z:=width G P i x) _ s (Int.le_refl _)
    apply Int.le_trans _ (room i li)
    apply sizeMono
    intro y p
    exact ⟨notSole p.1.1 i,Rat.le_trans (Rat.intCast_le_intCast.mpr p.2) u⟩
  let W := fun x => ¬∃ i, L i ∧ (sole G P i x ∨ A i x)
  have heavy : HasHeavy G P L W := by
    intro x wx
    apply Classical.byContradiction
    intro no
    have allL (i : V) (pi : P i) (e : G.adj x i) : L i :=
      Classical.byContradiction fun n => no ⟨i,pi,n,e⟩
    have d := frame.cover12 x
    have good : 0 < deg G P x := by omega
    rw [degSize] at good
    obtain ⟨i,pi,e⟩ := someP good
    have li := allL i pi e
    have t : ∃ j, P j ∧ G.adj x j ∧ i ≠ j := by
      apply Classical.byContradiction
      intro bad
      exact wx ⟨i,li,Or.inl ⟨e,fun j p u => Classical.byContradiction fun n =>
        bad ⟨j,p,u,Ne.symm n⟩⟩⟩
    obtain ⟨j,pj,g,ne⟩ := t
    have b := size2 (P:=fun v => P v ∧ G.adj x v) ⟨pi,e⟩ ⟨pj,g⟩ ne
    have two : deg G P x = 2 := by rw [degSize] at d ⊢; omega
    obtain ⟨l,a,u⟩ := owner x ⟨i,j,li,allL j pj g,ne,e,g⟩
    exact wx ⟨f x,l,Or.inr (kept _ _ l ⟨two,a,fun _ => rfl,Rat.le_trans u wz⟩ u)⟩
  have avail (i x : V) (li : L i) (wx : W x) (e : G.adj x i)
      (u : (width G P i x : Rat) ≤ z) : S i x := by
    have n := lightDemands frame subL heavy li wx e
    refine ⟨n.1,e,?_,u⟩
    rintro ⟨j,l,p,q,ne,a,b⟩
    exact False.elim (ne (oneFromHeavy frame subL heavy x j l wx p q a b))
  have out (i x : V) (li : L i) (wx : W x) : ¬A i x :=
    fun a => wx ⟨i,li,Or.inr a⟩
  refine ⟨W,A,subL,fun _ => Iff.rfl,heavy,?_,?_,fun i _ => (sel i).limit,?_,?_⟩
  · intro i x _ a
    have s := (sel i).sub x a
    exact ⟨s.1,s.2.1,s.2.2.2⟩
  · intro i j x p q a b
    by_cases e : i=j
    · exact e
    have u := (sel i).sub x a
    have v := (sel j).sub x b
    have d : twice G L x := ⟨i,j,p,q,e,u.2.1,v.2.1⟩
    exact (u.2.2.1 d).symm.trans (v.2.2.1 d)
  · intro i x li wx e
    have no : ¬ (width G P i x : Rat) ≤ w :=
      fun a => out i x li wx (kept i x li (avail i x li wx e (Rat.le_trans a wz)) a)
    grind
  · intro i x li wx e u
    exact (sel i).order x (avail i x li wx e u) (out i x li wx)

/-- Prefix including ties. Every assigned double must also be paid
in the same quota, even if its light-light assignment was arbitrary. -/
theorem Removed.prefix {A : V → V → Prop} {k : V → Int} {w z : Rat}
    (t : Removed G P L W A k w z) (frame : Frame G P r)
    (li : L i) (wx : W x) (e : G.adj x i) (u : (width G P i x : Rat) ≤ z) :
    size (A i) = k i ∧
    size (A i) + size (through G P W i x) ≤ size (closeTo G P i (width G P i x : Rat)) := by
  have h := t.earlier i x li wx e u
  refine ⟨h.1,?_⟩
  have dis (y : V) (a : A i y) (b : through G P W i x y) : False :=
    (t.exactW y).mp b.1 ⟨i,li,Or.inr a⟩
  rw [←cutSize (unionCut dis)]
  apply sizeMono
  rintro y (a|b)
  · exact ⟨notSole (t.assigned i y li a).1 i,Rat.intCast_le_intCast.mpr (h.2 y a)⟩
  · exact ⟨notSole (lightDemands frame t.sub t.heavy li b.1 b.2.1).1 i,
      Rat.intCast_le_intCast.mpr b.2.2⟩

end FixGraph.Front.Inversion

set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.constructW
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.Removed.prefix
