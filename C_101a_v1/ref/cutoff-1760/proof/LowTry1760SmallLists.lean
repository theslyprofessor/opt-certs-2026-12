/- Derived from SmallLists.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowNewMass

noncomputable section
open Classical
namespace FixGraph.Front.Inversion
set_option maxHeartbeats 3200000
set_option maxRecDepth 48000
variable {V J : Type} [Space V] [Space J]
variable {G : Graph V} {L L' : J → V → Prop} {S T : J → Prop}

/-- The lists may overlap. A common point counts as an edge to itself. -/
def hit (G : Graph V) (L : J → V → Prop) (i j : J) :=
  if i=j then 0 else onS (L i) (deg G (L j))

def clashes (G : Graph V) (S : J → Prop) (L : J → V → Prop) :=
  onS S (fun i => onS S (hit G L i))

def toll (G : Graph V) (T : J → Prop) (L : J → V → Prop) (x : V) :=
  onS T (fun j => deg G (L j) x)

theorem tollNN (G : Graph V) (T : J → Prop) (L : J → V → Prop) (x : V) :
    0 ≤ toll G T L x :=
  nonneg fun _ => Int.mul_nonneg (nn _) (dn _ _ _)

omit [Space J] in
theorem hitNN (G : Graph V) (L : J → V → Prop) (i j : J) : 0 ≤ hit G L i j := by
  unfold hit
  split
  · exact Int.le_refl _
  · exact nonneg fun _ => Int.mul_nonneg (nn _) (dn _ _ _)

theorem clashesNN (G : Graph V) (S : J → Prop) (L : J → V → Prop) :
    0 ≤ clashes G S L :=
  nonneg fun i => Int.mul_nonneg (nn _) (nonneg fun j =>
    Int.mul_nonneg (nn _) (hitNN G L i j))

omit [Space J] in
theorem hitSymm (G : Graph V) (L : J → V → Prop) (i j : J) :
    hit G L i j = hit G L j i := by
  by_cases e : i=j
  · subst j; rfl
  simp only [hit,if_neg e,if_neg (Ne.symm e)]
  exact cross G (L i) (L j)

theorem clashesMono (G : Graph V) (sub : ∀ i, S i → ∀ x, L' i x → L i x) :
    clashes G S L' ≤ clashes G S L := by
  apply onMono
  intro i pi
  apply onMono
  intro j pj
  unfold hit
  by_cases e : i=j
  · rw [if_pos e,if_pos e]; exact Int.le_refl _
  rw [if_neg e,if_neg e]
  apply mono
  intro x
  by_cases p : L' i x
  · rw [pos p,pos (sub i pi x p),Int.one_mul,Int.one_mul,degSize,degSize]
    apply sizeMono
    intro y a
    exact ⟨sub j pj y a.1,a.2⟩
  · rw [neg p,Int.zero_mul]
    exact Int.mul_nonneg (nn _) (dn _ _ _)

theorem removeList (G : Graph V) (L : J → V → Prop) {i : J} (p : S i) :
    let T := fun j => S j ∧ j≠i
    clashes G S L = clashes G T L + 2*onS (L i) (toll G T L) := by
  intro T
  have c : ∀ j, I (S j) = I (T j) + I (j=i) := dropPoint S i p
  have a (j : J) : onS S (hit G L j) = onS T (hit G L j) + hit G L i j := by
    rw [cut c,onOne,hitSymm G L j i]
  have b : onS T (hit G L i) = onS (L i) (toll G T L) := by
    unfold toll
    rw [onSwap]
    apply onEq
    intro j q
    exact if_neg (Ne.symm q.2)
  have e : hit G L i i=0 := if_pos rfl
  unfold clashes
  rw [cut c,onOne,a i,e,Int.add_zero,onEq (P:=T) (fun j _ => a j),onAdd,b]
  omega

private theorem tollOne {i : J} (G : Graph V) (L : J → V → Prop) (x : V)
    (p : T i) : deg G (L i) x ≤ toll G T L x := by
  have b := single (fun j => Int.mul_nonneg (nn (T j)) (dn G (L j) x)) i
  rw [pos p,Int.one_mul] at b
  exact b

private theorem tollTwo {i j : J} (G : Graph V) (L : J → V → Prop) (x : V)
    (p : T i) (q : T j) (ne : i≠j) :
    deg G (L i) x + deg G (L j) x ≤ toll G T L x := by
  let T' := fun l => T l ∧ l≠i
  have b := tollOne G L x (T:=T') (i:=j) ⟨q,Ne.symm ne⟩
  have c : toll G T L x = toll G T' L x + deg G (L i) x := by
    unfold toll
    rw [cut (A:=T') (B:=fun j => j=i) (dropPoint T i p),onOne]
  omega

private theorem shrinkPair {m j k b c f R : Int}
    (m0 : 0 ≤ m) (mj : m ≤ j) (jk : j ≤ k)
    (nb : 0 ≤ b) (nc : 0 ≤ c) (le : b+c ≤ f) (fj : f < j)
    (res : R + 2*m*f < 2*m*j) : R < 2*(j-b)*(k-c) := by
  have l := Int.mul_nonneg (show 0≤j-b by omega) (show 0≤k-j by omega)
  have q := Int.mul_nonneg nb nc
  have u := Int.mul_nonneg (show 0≤j-m by omega) (show 0≤j-f by omega)
  have d := Int.mul_nonneg (show 0≤j by omega) (show 0≤f-b-c by omega)
  grind

/-- Remove a shortest list at its least expensive point. All remaining
lists simultaneously satisfy the same strict product bounds. -/
theorem shorten (G : Graph V) (S : J → Prop) (L : J → V → Prop)
    (nonempty : ∃ i, S i)
    (full : ∀ i, S i → 0 < size (L i))
    (low : ∀ i j, S i → S j → i≠j → clashes G S L < 2 * size (L i) * size (L j)) :
    ∃ i x, S i ∧ L i x ∧
      let T := fun j => S j ∧ j≠i
      let L' := fun j => misses G (L j) x
      (∀ j, T j → 0 < size (L' j)) ∧
      ∀ j k, T j → T k → j≠k → clashes G T L' < 2 * size (L' j) * size (L' k) := by
  obtain ⟨i,pi,sm⟩ := minOn (P:=S) (fun i => size (L i)) nonempty
  let T := fun j => S j ∧ j≠i
  obtain ⟨x,xp,near⟩ := minOn (P:=L i) (toll G T L) (someP (full i pi))
  let U := fun j => misses G (L j) x
  have minCost : onS (L i) (fun _ => toll G T L x) ≤ onS (L i) (toll G T L) := onMono near
  rw [onConst] at minCost
  have m := full i pi
  have mono' : clashes G T U ≤ clashes G T L :=
    clashesMono G (fun _ _ _ p => p.1)
  have split : clashes G S L = clashes G T L + 2*onS (L i) (toll G T L) := removeList G L pi
  have rest (j : J) (pj : T j) :
      clashes G T U + 2 * size (L i) * toll G T L x < 2 * size (L i) * size (L j) := by
    have := low i j pi pj.1 (Ne.symm pj.2)
    grind
  have avoid (j : J) (pj : T j) : toll G T L x < size (L j) := by
    have b := rest j pj
    have c := clashesNN G T U
    apply Classical.byContradiction
    intro bad
    have p := Int.mul_nonneg (show 0 ≤ size (L i) by omega)
       (show 0 ≤ toll G T L x-size (L j) by omega)
    grind
  have cutL (j : J) : size (U j) = size (L j)-deg G (L j) x := by
    have h := splitMissing G (L j) x
    unfold U
    omega
  refine ⟨i,x,pi,xp,?_,?_⟩
  · intro j pj
    have b := avoid j pj
    have c := tollOne G L x (T:=T) (i:=j) pj
    have d := cutL j
    change 0 < size (U j)
    omega
  · intro j k pj pk ne
    change clashes G T U < 2*size (U j)*size (U k)
    rw [cutL j,cutL k]
    have c := tollTwo G L x (T:=T) (i:=j) (j:=k) pj pk ne
    by_cases jk : size (L j) ≤ size (L k)
    · exact shrinkPair (by omega) (sm j pj.1) jk (dn _ _ _) (dn _ _ _) c (avoid j pj) (rest j pj)
    · have b := shrinkPair (show 0 ≤ size (L i) by omega) (sm k pk.1)
        (show size (L k) ≤ size (L j) by omega) (dn G (L k) x) (dn G (L j) x)
        (by rw [Int.add_comm];exact c) (avoid k pk) (rest k pk)
      grind

/-- Given lists indexed by S, if every pair product strictly exceeds
the total number of unoriented clashes, there is a free set of size |S|
drawn from those lists, with one choice per stage of the recursion. -/
theorem listSelection (G : Graph V) (S : J → Prop) (L : J → V → Prop)
    (full : ∀ i, S i → 0 < size (L i))
    (low : ∀ i j, S i → S j → i≠j → clashes G S L < 2*size (L i)*size (L j)) :
    ∃ E, Free G (fun x => ∃ i, S i ∧ L i x) E ∧ size E = size S := by
  generalize h : (size S).toNat = n
  induction n generalizing S L with
  | zero =>
    have no : size S=0 := by have := sz S; omega
    exact ⟨fun _ => False,⟨by simp,by simp⟩,by rw [no];simp [size,I,const]⟩
  | succ n ih =>
    obtain ⟨i,x,p,a,b,c⟩ := shorten G S L (someP (by omega)) full low
    let T := fun j => S j ∧ j≠i
    let U := fun j => misses G (L j) x
    have cnt : size T+1=size S := apartOne S i p
    obtain ⟨E,free,order⟩ := ih T U b c (by omega)
    have old : Free G (fun y => ∃ j, S j ∧ L j y) E := by
      refine ⟨?_,free.sep⟩
      intro y py
      obtain ⟨j,v,u⟩ := free.inside y py
      exact ⟨j,v.1,u.1⟩
    have omitX (y : V) (py : E y) : ¬G.adj x y := by
      obtain ⟨_,_,u⟩ := free.inside y py
      exact u.2
    refine ⟨_,enlarge old (x:=x) ⟨i,p,a⟩ omitX,?_⟩
    rw [addPoint E x (fun u => omitX x u (G.refl x)),order,cnt]

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.shorten
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.listSelection
