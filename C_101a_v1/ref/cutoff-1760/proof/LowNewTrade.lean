/- Derived from Trade.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Adapted imports and estimates for the three-row argument in the 1,760 proof. -/
import LowNewCrossings
noncomputable section
open Classical
namespace FixGraph.Front
set_option maxHeartbeats 3200000
variable {r : Int}

variable {V : Type} [Space V]
variable {G : Graph V} {P U W : V → Prop} {i j k x y : V}

/-- Restriction to points with no support on the reserved independent set. -/
theorem reserve (m : cap G W r) (p : Free G W P)
    (ins : ∀ x, U x → W x) (off : ∀ x, U x → ∀ y, P y → ¬G.adj x y) :
    cap G U (r-size P) := by
  intro A sub sep
  let B := fun x => A x ∨ P x
  have s (x : V) : I (B x) = I (A x) + I (P x) := by
    by_cases a : A x
    · have na : ¬P x := fun t => off _ (sub _ a) x t (G.refl _)
      simp [I,B,a,na]
    · simp [I,B,a]
  have z : size B ≤ r := by
    refine m _ (fun x a => a.elim (fun t => ins x (sub _ t)) (p.inside x)) ?_
    intro x y hx hy l
    rcases hx with a|a <;> rcases hy with b|b
    · exact sep x y a b l
    · exact False.elim (off _ (sub _ a) _ b l)
    · exact False.elim (off _ (sub _ b) _ a (G.sym l))
    · exact p.sep _ _ a b l
  rw [cutSize s] at z
  omega

/-- No independent triple has all its pivot neighbors in a fixed pair. -/
theorem pairCap (h : Frame G P r) (m : cap G (allV V) r) (a : P i) (p : P j) (b : j≠i) :
    cap G (fun x => ∀ v, P v → G.adj x v → v=i ∨ v=j) 2 := by
  let L := fun v => P v ∧ v≠i
  let B := fun v => L v ∧ v≠j
  have u : size L + 1 = size P := apartOne P i a
  have v : size B + 1 = size L := apartOne L j ⟨p,b⟩
  have w : r-size B=2 := by have := h.order;omega
  rw [←w]
  have f : Free G (allV V) B :=
    ⟨fun _ _ => trivial,fun _ _ c d => h.free.sep _ _ c.1.1 d.1.1⟩
  exact reserve m f (fun _ _ => trivial) (fun _ t _ c z => (t _ c.1.1 z).elim c.1.2 c.2)

def commonMiss (G : Graph V) (P : V → Prop) (x y j : V) :=
  fun v => sole G P j v ∧ ¬G.adj x v ∧ ¬G.adj y v

/-- A missing pair in one row cannot have common miss lists larger than the
crossing budget. Applies to single and double supports and unequal thresholds. -/
theorem trade (h : Frame G P r) (m : cap G (allV V) r)
    (a : P i) (p : P j) (b : j≠i) (w : P k) (e : k≠i)
    (q : ∀ u, P u → G.adj x u → u=i ∨ u=j)
    (z : ∀ u, P u → G.adj y u → u=i ∨ u=k)
    (bj : j=k → size (commonMiss G P x y j)>0)
    (big : j≠k → (r-1)+(r-size (sole G P j)-1)*(r-size (sole G P k)-1) <
       size (commonMiss G P x y j)*size (commonMiss G P x y k)) :
    G.adj x y := by
  apply Classical.byContradiction;intro no
  let X := commonMiss G P x y
  let L := fun a => P a ∧ a≠i
  let B := fun a => L a ∧ a≠j
  let T := fun a => B a ∧ a≠k
  have l : size L + 1 = size P := apartOne P i a
  have g : size B + 1 = size L := apartOne L j ⟨p,b⟩
  have dt : size B + 2 = r := by have := h.order;omega
  have f : Free G (allV V) T :=
    ⟨fun _ _ => trivial,fun _ _ c d => h.free.sep _ _ c.1.1.1 d.1.1.1⟩
  have dx : ∀ a, T a → ¬ G.adj x a := by
    intro a c adj
    exact (q a c.1.1.1 adj).elim c.1.1.2 c.1.2
  have f1 := enlarge f (x:=x) trivial dx
  have dy : ∀ a, (T a ∨ a=x) → ¬ G.adj y a := by
    rintro a (c|rfl) adj
    · exact (z a c.1.1.1 adj).elim c.1.1.2 c.2
    · exact no (G.sym adj)
  have f2 := enlarge f1 (x:=y) trivial dy
  have du (u : V) (c : X j u) : ∀ a, ((T a ∨ a=x) ∨ a=y) → ¬ G.adj u a := by
    rintro a ((d|rfl)|rfl) adj
    · exact d.1.2 (c.1.2 _ d.1.1.1 adj)
    · exact c.2.1 (G.sym adj)
    · exact c.2.2 (G.sym adj)
  by_cases ne : j=k
  · have o : size T = size B := by
      apply szEq;intro v
      exact ⟨And.left,fun d => ⟨d,fun eq => d.2 (eq.trans ne.symm)⟩⟩
    obtain ⟨u,c⟩ := someP (bj ne)
    have d := du u c
    have f3 := enlarge f2 (x:=u) trivial d
    have n := m _ f3.inside f3.sep
    rw [addPoint _ u (fun p => d _ p (G.refl _)),
      addPoint _ y (fun p => dy _ p (G.refl _)),addPoint _ x (fun p => dx _ p (G.refl _))] at n
    omega
  have o : size T + 1 = size B := apartOne B k ⟨⟨w,e⟩,Ne.symm ne⟩
  have comp : ∀ u v, X j u → X k v → G.adj u v := by
    intro u v c d
    apply Classical.byContradiction;intro h0
    have a1 := du u c
    have f3 := enlarge f2 (x:=u) trivial a1
    have a2 : ∀ a, (((T a ∨ a=x) ∨ a=y) ∨ a=u) → ¬ G.adj v a := by
      rintro a (((l|rfl)|rfl)|rfl) adj
      · exact l.2 (d.1.2 _ l.1.1.1 adj)
      · exact d.2.1 (G.sym adj)
      · exact d.2.2 (G.sym adj)
      · exact h0 (G.sym adj)
    have f4 := enlarge f3 (x:=v) trivial a2
    have n := m _ f4.inside f4.sep
    rw [addPoint _ v (fun p => a2 _ p (G.refl _)),addPoint _ u (fun p => a1 _ p (G.refl _)),
      addPoint _ y (fun p => dy _ p (G.refl _)),addPoint _ x (fun p => dx _ p (G.refl _))] at n
    omega
  have lb := rectangle (A:=sole G P j) (B:=sole G P k) (fun _ l => l.1) (fun _ l => l.1) comp
  have ub := (joins h (h.rows j p) (h.rows k w) (apartRows p ne)).1
  exact (Int.not_le.mpr (big ne)) (Int.le_trans lb ub)
end FixGraph.Front
set_option pp.fullNames true in
#print axioms FixGraph.Front.reserve
set_option pp.fullNames true in
#print axioms FixGraph.Front.pairCap
set_option pp.fullNames true in
#print axioms FixGraph.Front.trade
