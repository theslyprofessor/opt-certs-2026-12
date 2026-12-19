import Rigidity
noncomputable section
open Classical
namespace FixGraph
set_option maxHeartbeats 1600000
variable {V C : Type} [Space V] [Space C]

/-- Ordinary undirected, loopless input graph. -/
structure Edges (V : Type) where
  e : V → V → Prop
  no : ∀ x, ¬ e x x
  sym : ∀ {x y}, e x y → e y x
def union (H D : Edges V) : Edges V where
  e x y := H.e x y ∨ D.e x y
  no x h := h.elim (H.no x) (D.no x)
  sym h := h.imp H.sym D.sym

/-- The color layers use closed adjacency, i.e. with a diagonal for counting. -/
structure Paint (H : Edges V) (G : C → Graph V) : Prop where
  support : ∀ x y, x ≠ y → ((∃ i, (G i).adj x y) ↔ H.e x y)
  unique : ∀ {i j x y}, x ≠ y → (G i).adj x y → (G j).adj x y → i=j

/-- A resolution is a partition of the edges into clique factors.
Each layer is an equivalence relation with all classes of size a. -/
def Resolves (H : Edges V) (C : Type) (a : Int) :=
  ∃ F : C → Graph V, Paint H F ∧
    (∀ i x, deg (F i) (allV V) x = a) ∧
    (∀ i x y z, (F i).adj x y → (F i).adj y z → (F i).adj x z)
def degree (H : Edges V) (x : V) := size (H.e x)
def twiceEdges (H : Edges V) := sum (degree H)
def centers (H D : Edges V) (x : V) :=
  ∃ y z, D.e y z ∧ H.e x y ∧ H.e x z

variable {H D : Edges V} {G : C → Graph V}
omit [Space V] in
theorem paints (p : Paint H G) (x y : V) :
    sum (fun i => I ((G i).adj x y)) = num C * I (y=x) + I (H.e x y) := by
  by_cases e : y=x
  · subst y;simp [I,H.no,fun i => (G i).refl x,const]
  rw [neg e,Int.mul_zero,Int.zero_add]
  by_cases h : H.e x y
  · obtain ⟨i,hi⟩ := (p.support x y (Ne.symm e)).mpr h
    rw [pos h,←sing i]
    apply eq;intro j
    rw [show (G j).adj x y ↔ j=i from
      ⟨fun a => p.unique (Ne.symm e) a hi,fun a => a.symm ▸ hi⟩]
  · have hn (i : C) : ¬(G i).adj x y := fun b => h ((p.support x y (Ne.symm e)).mp ⟨i,b⟩)
    simp [I,hn,h,const]

theorem degreeSum (p : Paint H G) (x : V) (A : V → Prop) :
    sum (fun i => deg (G i) A x) =
      num C * I (A x) + onS A (fun y => I (H.e x y)) := by
  unfold deg
  rw [←onSum]
  have a : onS A (fun y => I (y=x)) = I (A x) := by
    have b : onS A (fun y => I (y=x)) = onS (fun y => y=x) (fun y => I (A y)) := by
      unfold onS;apply eq;intro y;exact Int.mul_comm _ _
    rw [b,onOne]
  simp only [paints p,onAdd,onMul,a]

theorem plain (A : V → Prop) :
    onS (allV V) (fun y => I (A y)) = size A :=
  partitionSize (fun _ _ => trivial)

omit [Space V] in
theorem noExtra {W : V → Prop} (extra : ∀ x y, D.e x y → ¬W x ∧ ¬W y)
    (x y : V) (side : W x ∨ W y) :
    (union H D).e x y ↔ H.e x y := by
  refine ⟨?_,Or.inl⟩
  intro e
  exact Or.resolve_right e (fun h => by have := extra x y h;grind)

def model (H D : Edges V) (G : C → Graph V) (W : V → Prop) (q r : Int)
    (hq : 1 ≤ q) (hr : 1 ≤ r) (order : num V = (q+1)*r)
    (reg : ∀ x, degree H x = num C*q)
    (core : ∀ x y, H.e x y → W x ∨ W y)
    (extra : ∀ x y, D.e x y → ¬W x ∧ ¬W y)
    (paint : Paint (union H D) G) (alpha : ∀ i, cap (G i) (allV V) r) :
    System V C where
  W := W
  G := G
  q := q
  r := r
  hq := hq
  hr := hr
  order := order
  valid := alpha
  unique := paint.unique
  regW x hx := by
    rw [degreeSum paint,pos (show allV V x from trivial),plain]
    have e : size ((union H D).e x) = degree H x :=
      szEq fun y => noExtra extra x y (.inl hx)
    rw [e,reg];grind
  regT y ty := by
    rw [degreeSum paint,neg ty,Int.mul_zero,Int.zero_add]
    have h : onS W (fun x => I ((union H D).e y x)) = onS W (fun x => I (H.e y x)) := by
      apply onEq;intro x hx;rw [noExtra extra _ _ (.inr hx)]
    rw [h,partitionSize (fun x hx => (core y x hx).resolve_left ty)]
    exact reg y

theorem totalExtras {W : V → Prop} (p : Paint (union H D) G)
    (core : ∀ x y, H.e x y → W x ∨ W y)
    (extra : ∀ x y, D.e x y → ¬W x ∧ ¬W y) :
    sum (fun i => onS (outside W) (fun x => deg (G i) (outside W) x - 1)) = twiceEdges D := by
  rw [←onSum]
  have h : onS (outside W) (fun x => sum (fun i => deg (G i) (outside W) x - 1)) =
      onS (outside W) (degree D) := by
    apply onEq;intro x tx
    rw [sub,const,degreeSum p,pos tx]
    have e : onS (outside W) (fun y => I ((union H D).e x y)) = degree D x := by
      have aux : onS (outside W) (fun y => I ((union H D).e x y)) =
          onS (outside W) (fun y => I (D.e x y)) := by
        apply onEq;intro y ty
        have no : ¬H.e x y := fun a => ty ((core _ _ a).resolve_left tx)
        simp [union,no]
      rw [aux]
      exact partitionSize (P:=D.e x) (fun y e => (extra x y e).2)
    rw [e];omega
  rw [h];unfold onS twiceEdges;apply eq;intro x
  by_cases tx : outside W x
  · rw [pos tx,Int.one_mul]
  · have no (y : V) : ¬D.e x y := fun a => tx (extra x y a).1
    simp [degree,size,I,no,const]

/-- Bounds from the input graph. All new edges lie outside W. -/
theorem bounds (H D : Edges V) (G : C → Graph V) (W : V → Prop) (q r : Int)
    (hq : 1 ≤ q) (hr : 1 ≤ r) (order : num V = (q+1)*r)
    (reg : ∀ x, degree H x = num C*q)
    (core : ∀ x y, H.e x y → W x ∨ W y)
    (extra : ∀ x y, D.e x y → ¬W x ∧ ¬W y)
    (paint : Paint (union H D) G) (alpha : ∀ i, cap (G i) (allV V) r)
    (blocked : ¬Resolves H C (q+1)) :
    2*(q+1) ≤ twiceEdges D ∧ 2*q ≤ size (centers H D) := by
  let S := model H D G W q r hq hr order reg core extra paint alpha
  have need : ∃ x, S.W x ∧ S.repeats x := by
    apply Classical.byContradiction;intro bad
    have safe : ∀ x, S.W x → ¬S.repeats x := fun x w h => bad ⟨x,w,h⟩
    apply blocked
    refine ⟨S.strip,⟨?_,?_⟩,S.reg safe,S.transitive safe⟩
    · intro x y ne
      constructor
      · intro h
        obtain ⟨i,hi⟩ := h
        have side : W x ∨ W y := (Or.resolve_left hi ne).2
        exact (noExtra extra x y side).mp ((paint.support x y ne).mp ⟨i,S.gOf hi⟩)
      · intro h
        obtain ⟨i,hi⟩ := (paint.support x y ne).mpr (Or.inl h)
        exact ⟨i,Or.inr ⟨hi,core x y h⟩⟩
    · intro i j x y ne h g
      exact S.unique ne (S.gOf h) (S.gOf g)
  obtain ⟨x,wx,rx⟩ := need
  have price : S.twice = twiceEdges D := totalExtras paint core extra
  obtain ⟨edges,neigh⟩ := S.repair wx rx
  rw [price] at edges
  refine ⟨edges,Int.le_trans neigh (sizeMono ?_)⟩
  intro v hv
  obtain ⟨w,i,b⟩ := hv
  obtain ⟨y,z,t,u,ne,a,c⟩ := degTwo b
  have f : (union H D).e y z := (paint.support y z ne).mp ⟨i,S.forced w t u a c⟩
  have dyz : D.e y z := Or.resolve_left f (fun h => u ((core y z h).resolve_left t))
  have n : v ≠ y := fun e => t (e ▸ w)
  have m : v ≠ z := fun e => u (e ▸ w)
  exact ⟨y,z,dyz,(noExtra extra v y (.inl w)).mp ((paint.support v y n).mp ⟨i,a⟩),
    (noExtra extra v z (.inl w)).mp ((paint.support v z m).mp ⟨i,c⟩)⟩

/-- Lower bounds for coloring a regular graph repaired inside an independent set.
The cardinality of T need not be assumed. -/
theorem repair_bound (H D : Edges V) (G : C → Graph V) (T : V → Prop) (a r : Int)
    (ha : 2 ≤ a) (hr : 1 ≤ r) (order : num V = a*r)
    (reg : ∀ x, degree H x = num C*(a-1))
    (indep : ∀ x y, T x → T y → ¬ H.e x y)
    (inside : ∀ x y, D.e x y → T x ∧ T y)
    (paint : Paint (union H D) G) (alpha : ∀ i, cap (G i) (allV V) r)
    (blocked : ¬Resolves H C a) :
    2*a ≤ twiceEdges D ∧ 2*(a-1) ≤ size (centers H D) := by
  have h : a-1+1 = a := by omega
  have c (x y) (e : H.e x y) : outside T x ∨ outside T y := by
    by_cases t : T x
    · exact .inr (fun u => indep _ _ t u e)
    · exact .inl t
  have d (x y) (e : D.e x y) : ¬outside T x ∧ ¬outside T y :=
    ⟨fun b => b (inside x y e).1,fun b => b (inside x y e).2⟩
  have ans := bounds H D G (outside T) (a-1) r (by omega) hr (by rw [h,order])
    reg c d paint alpha (by rw [h];exact blocked)
  rw [h] at ans
  exact ans

end FixGraph
set_option pp.fullNames true in
#check FixGraph.repair_bound
set_option pp.fullNames true in
#print axioms FixGraph.repair_bound
set_option pp.fullNames true in
#print axioms FixGraph.turan
set_option pp.fullNames true in
#print axioms FixGraph.System.bounds
set_option pp.fullNames true in
#print axioms FixGraph.System.transitive
