/- Derived from Contacts.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Adapted imports and estimates for the three-row argument in the 1,760 proof. -/
import LowNewCrossings
noncomputable section
open Classical
namespace FixGraph.Front
set_option maxHeartbeats 3200000
variable {V : Type} [Space V]
variable {G : Graph V} {P : V → Prop} {r : Int} {i j x y : V}

def Small (G : Graph V) (P : V → Prop) (r : Int) :=
  ∀ i, P i → 10*(r-size (sole G P i)) ≤ r

def Owner (G : Graph V) (P : V → Prop) (r : Int) (x i : V) :=
  P i ∧ G.adj x i ∧ 9*size (misses G (sole G P i) x) ≤ r

def Hot (G : Graph V) (P : V → Prop) (r : Int) (x j : V) :=
  25*size (misses G (sole G P j) x) ≤ 13*r

def Cold (G : Graph V) (P : V → Prop) (r : Int) (i x : V) :=
  ∀ j, P j → j≠i → ¬Hot G P r x j

theorem smallOwners (h : Frame G P r) (m : cap G (allV V) r) (hr : 999 ≤ r)
    (b : Small G P r) (z : V) : ∃ i, Owner G P r z i := by
  have d := seen h.free m h.order z
  rw [degSize] at d
  obtain ⟨i,a,e⟩ := someP (show size (fun v => P v ∧ G.adj z v) > 0 by omega)
  by_cases t : 9*size (misses G (sole G P i) z) ≤ r
  · exact ⟨i,a,e,t⟩
  have u : ∃ j, P j ∧ G.adj z j ∧ i≠j := by
    apply Classical.byContradiction;intro c
    have l : sole G P i z := ⟨e,fun j p w => Classical.byContradiction fun g => c ⟨j,p,w,Ne.symm g⟩⟩
    have f : size (misses G (sole G P i) z) = 0 := by
      have v (x : V) : ¬misses G (sole G P i) z x := fun q => q.2 (h.rows i a _ _ l q.1)
      unfold size;rw [eq (fun x => neg (v x)),const,Int.mul_zero]
    omega
  obtain ⟨j,p,w,ij⟩ := u
  refine ⟨j,p,w,?_⟩
  apply Classical.byContradiction;intro s
  let X := size (misses G (sole G P i) z)
  let Y := size (misses G (sole G P j) z)
  let A := r-size (sole G P i)-1
  let B := r-size (sole G P j)-1
  have v : (X-1)*(Y-1) ≤ A*B+1 := (missedProduct h m a p ij e w).2
  have l : -1 ≤ A := by unfold A;have := h.limit i a;omega
  have l' : -1 ≤ B := by unfold B;have := h.limit j p;omega
  have f : A+2 ≤ X-1 := by unfold X A;have := b i a;omega
  have g : B+2 ≤ Y-1 := by unfold Y B;have := b j p;omega
  have r1 : 100 ≤ X-1 := by unfold X;omega
  have r2 : 100 ≤ Y-1 := by unfold Y;omega
  have t1 := Int.mul_nonneg (show 0 ≤ (X-1)-A-2 by omega) (show 0 ≤ B+1 by omega)
  have t2 := Int.mul_nonneg (show 0 ≤ (Y-1)-B-2 by omega) (show 0 ≤ X-2 by omega)
  have t3 := Int.mul_nonneg (show 0 ≤ (X-1)-A-2 by omega) (show 0 ≤ Y-2 by omega)
  have t4 := Int.mul_nonneg (show 0 ≤ (Y-1)-B-2 by omega) (show 0 ≤ A+1 by omega)
  grind

theorem coldMiss (_h : Frame G P r) (s : Cold G P r i x) (t : Cold G P r i y)
    (p : P j) (b : j≠i) :
    25*size (fun v => sole G P j v ∧ ¬G.adj x v ∧ ¬G.adj y v) >
        25*(r-size (sole G P j))+r := by
  let A := sole G P j
  have l := s j p b
  have u := t j p b
  unfold Hot at l u
  have v : size (misses G A x) + size (misses G A y) ≤
      size A + size (fun z => A z ∧ ¬ G.adj x z ∧ ¬ G.adj y z) := by
    unfold size;rw [←add,←add];apply mono;intro z
    by_cases a : A z <;> by_cases f : G.adj x z <;> by_cases g : G.adj y z <;>
      simp [misses,I,a,f,g]
  unfold A at v
  omega

theorem otherSupport (h : Frame G P r) (a : P i) (u : G.adj x i)
    (hr : 999 ≤ r) :
    ∃ j, P j ∧ j≠i ∧ ∀ k, P k → G.adj x k → k=i ∨ k=j := by
  by_cases s : ∃ j, P j ∧ j≠i ∧ G.adj x j
  · obtain ⟨j,p,n,z⟩ := s
    exact ⟨j,p,n,(twoNeighbours h a p (Ne.symm n) u z).2.2⟩
  have v := apartOne P i a
  have := h.order
  obtain ⟨j,p,n⟩ := someP (show size (fun j => P j ∧ j≠i)>0 by omega)
  exact ⟨j,p,n,fun k q t => Or.inl (Classical.byContradiction fun e => s ⟨k,q,e,t⟩)⟩

private theorem forceProduct {r d e u v : Int} (hr : r≥999)
    (a : 0≤d) (b : 0≤e) (c : 25*u>25*d+r) (g : 25*v>25*e+r) :
    (r-1)+(d-1)*(e-1) < u*v := by
  have f := Int.mul_nonneg (show 0≤25*u-25*d-r by omega) (show 0≤25*v by omega)
  have l := Int.mul_nonneg (show 0≤25*d+r by omega) (show 0≤25*v-25*e-r by omega)
  have n := Int.mul_nonneg (show 0≤r by omega) (show 0≤r-999 by omega)
  have h := Int.mul_nonneg (show 0≤r by omega) (show 0≤d+e by omega)
  grind

theorem coldClique (h : Frame G P r) (m : cap G (allV V) r) (hr : 999 ≤ r)
    (a : P i) (u : G.adj x i) (v : G.adj y i)
    (s : Cold G P r i x) (t : Cold G P r i y) : G.adj x y := by
  apply Classical.byContradiction;intro no
  obtain ⟨j,p,b,q⟩ := otherSupport h a u hr
  obtain ⟨k,w,e,z⟩ := otherSupport h a v hr
  let X := fun a u => sole G P a u ∧ ¬G.adj x u ∧ ¬G.adj y u
  have bj : 25*size (X j)>25*(r-size (sole G P j))+r := coldMiss h s t p b
  have bk : 25*size (X k)>25*(r-size (sole G P k))+r := coldMiss h s t w e
  have dj := h.limit j p
  have dk := h.limit k w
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
    obtain ⟨u,c⟩ := someP (show size (X j)>0 by omega)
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
  have ft := forceProduct hr (Int.sub_nonneg_of_le dj) (Int.sub_nonneg_of_le dk) bj bk
  omega

end FixGraph.Front
set_option pp.fullNames true in
#print axioms FixGraph.Front.coldClique
