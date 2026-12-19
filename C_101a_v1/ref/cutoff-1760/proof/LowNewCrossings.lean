/- Derived from Crossings.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Adapted imports and estimates for the three-row argument in the 1,760 proof. -/
import LowNewColouring
noncomputable section
open Classical
namespace FixGraph.Front
set_option maxHeartbeats 3200000
variable {V : Type} [Space V]
variable {G : Graph V} {W A B P : V → Prop} {r : Int} {i j z : V}

def misses (G : Graph V) (A : V → Prop) (x : V) :=
  fun v => A v ∧ ¬ G.adj x v

def DoubleAt (G : Graph V) (P : V → Prop) (i j z : V) :=
  G.adj z i ∧ G.adj z j ∧ ∀ v, P v → G.adj z v → v=i ∨ v=j

theorem twoNeighbours (h : Frame G P r) (a : P i) (b : P j) (ij : i≠j)
    (zi : G.adj z i) (zj : G.adj z j) : DoubleAt G P i j z := by
  refine ⟨zi,zj,?_⟩
  intro v p zv
  by_cases q : v=i
  · exact Or.inl q
  right
  apply Classical.byContradiction;intro ne
  let N := fun u => P u ∧ G.adj z u
  have n := size2 (P:=fun u => N u ∧ u≠v) ⟨⟨a,zi⟩,Ne.symm q⟩ ⟨⟨b,zj⟩,Ne.symm ne⟩ ij
  have t := apartOne N v ⟨p,zv⟩
  have e : deg G P z = size N := degSize _ _ _
  have d := h.cover12 z
  omega

omit [Space V] in
theorem apartRows (a : P i) (ij : i≠j) (x : V) (p : sole G P i x) (q : sole G P j x) :
    False := ij (q.2 _ a p.1)

theorem joinMisses (h : Frame G P r) (m : cap G (allV V) r) (a : P i) (b : P j)
    (ij : i≠j) (z2 : DoubleAt G P i j z) :
    ∀ x y, misses G (sole G P i) z x → misses G (sole G P j) z y → G.adj x y := by
  intro x y hx hy
  apply Classical.byContradiction;intro no
  let L := fun v => P v ∧ v≠i
  let T := fun v => L v ∧ v≠j
  have u := apartOne P i a
  have w := apartOne L j ⟨b,Ne.symm ij⟩
  have e : size T + 2 = r := by
    change size L + 1 = size P at u
    change size T + 1 = size L at w
    have := h.order
    omega
  have t : Free G (allV V) T :=
    ⟨fun _ _ => trivial,fun _ _ p q => h.free.sep _ _ p.1.1 q.1.1⟩
  have dz : ∀ v, T v → ¬ G.adj z v := by
    intro v p adj
    exact (z2.2.2 v p.1.1 adj).elim p.1.2 p.2
  have t1 := enlarge t (x:=z) trivial dz
  have dx : ∀ v, (T v ∨ v=z) → ¬ G.adj x v := by
    rintro v (p|rfl) adj
    · exact p.1.2 (hx.1.2 v p.1.1 adj)
    · exact hx.2 (G.sym adj)
  have t2 := enlarge t1 (x:=x) trivial dx
  have dy : ∀ v, ((T v ∨ v=z) ∨ v=x) → ¬ G.adj y v := by
    rintro v ((p|rfl)|rfl) adj
    · exact p.2 (hy.1.2 v p.1.1 adj)
    · exact hy.2 (G.sym adj)
    · exact no (G.sym adj)
  have t3 := enlarge t2 (x:=y) trivial dy
  have k := m _ t3.inside t3.sep
  rw [addPoint _ y (fun p => dy _ p (G.refl _)),
    addPoint _ x (fun p => dx _ p (G.refl _)),addPoint _ z (fun p => dz _ p (G.refl _))] at k
  omega

theorem rectangle {X Y : V → Prop} (x : ∀ v, X v → A v) (y : ∀ v, Y v → B v)
    (completeXY : ∀ u v, X u → Y v → G.adj u v) :
    size X * size Y ≤ onS A (deg G B) := by
  rw [←onConst X (size Y)]
  have z : onS X (fun _ => size Y) ≤ onS X (deg G B) := by
    apply onMono;intro u p
    rw [degSize]
    exact sizeMono fun v q => ⟨y _ q,completeXY _ _ p q⟩
  apply Int.le_trans z
  apply mono;intro u
  by_cases p : X u
  · rw [pos p,pos (x _ p)]
    exact Int.le_refl _
  · rw [neg p,Int.zero_mul]
    exact Int.mul_nonneg (nn _) (dn _ _ _)

theorem cliqueVol (g : clique G A) : vol G A = size A * size A := by
  have h : onS A (deg G A) = onS A (fun _ => size A) := by
    apply onEq;intro x p
    rw [degSize];apply szEq;intro y
    exact ⟨And.left,fun q => ⟨q,g x y p q⟩⟩
  exact h.trans (onConst A _)

theorem joins (h : Frame G P r) (a : clique G A) (b : clique G B)
    (apart : ∀ x, A x → B x → False) :
    onS A (deg G B) ≤ (r-1) + (r-size A-1)*(r-size B-1) ∧
    ∀ z, ¬A z → ¬B z → onS A (deg G B) - size (misses G A z) - size (misses G B z) ≤
        (r-size A-1)*(r-size B-1) := by
  let U := fun x => A x ∨ B x
  have cutU (x : V) : I (U x) = I (A x) + I (B x) := by
    by_cases p : A x
    · simp [I,U,p,show ¬B x from apart x p]
    · simp [I,U,p]
  have eqn : vol G U = size A*size A + 2*onS A (deg G B) + size B*size B := by
    have q : onS A (deg G U) = vol G A + onS A (deg G B) := by
      unfold vol;rw [←onAdd];exact onEq (fun x _ => degCut G cutU x)
    rw [volCut G cutU,q,cliqueVol a,cliqueVol b]
    omega
  have e := cutSize cutU
  constructor
  · have t := h.localBound U
    rw [eqn,e] at t
    grind
  intro z ha hb
  have k : ¬ U z := fun p => p.elim ha hb
  have f (X : V → Prop) : size X = deg G X z + size (misses G X z) := by
    rw [degSize]
    apply cutSize
    intro x;by_cases p : G.adj z x <;> simp [I,misses,p]
  have u := h.localBound (fun x => U x ∨ x=z)
  rw [volAdd G k,addPoint _ z k,eqn,e,degCut G cutU] at u
  rw [show deg G A z = size A - size (misses G A z) by have := f A;omega,
      show deg G B z = size B - size (misses G B z) by have := f B;omega] at u
  grind

theorem missedProduct (h : Frame G P r) (m : cap G (allV V) r) (a : P i) (b : P j)
    (ij : i≠j) (zi : G.adj z i) (zj : G.adj z j) :
    let A := sole G P i
    let B := sole G P j
    onS A (deg G B) ≤ (r-1) + (r-size A-1)*(r-size B-1) ∧
    (size (misses G A z) - 1)*(size (misses G B z) - 1) ≤
       (r-size A-1)*(r-size B-1) + 1 := by
  have g := joins h (h.rows i a) (h.rows j b) (apartRows a ij)
  have t := g.2 z (fun u => ij (u.2 _ b zj).symm) (fun u => ij (u.2 _ a zi))
  have w := rectangle (A:=sole G P i) (B:=sole G P j)
    (fun _ p => p.1) (fun _ p => p.1)
    (joinMisses h m a b ij (twoNeighbours h a b ij zi zj))
  exact ⟨g.1,by grind⟩
end FixGraph.Front
set_option pp.fullNames true in
#print axioms FixGraph.Front.missedProduct
