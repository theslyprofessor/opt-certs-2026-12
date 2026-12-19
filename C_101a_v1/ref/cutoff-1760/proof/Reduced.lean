import Pivot
noncomputable section
open Classical
namespace FixGraph.Front
set_option maxHeartbeats 2200000
variable {V C : Type} [Space V] [Space C]
variable {F : C → Graph V} {G : Graph V} {P : V → Prop} {r : Int}

/-- A maximum independent set suffices for the row clique assertion. -/
theorem fullRow (h : Free G (allV V) P) (capG : cap G (allV V) r)
    (n : size P = r) {i} (a : P i) : clique G (sole G P i) := by
  intro x y sx sy
  let B := fun z => P z ∧ z≠i
  have b : Free G (allV V) B := ⟨fun _ _ => trivial,fun _ _ p q => h.sep _ _ p.1 q.1⟩
  have nx : ¬B x := fun p => p.2 (sx.2 x p.1 (G.refl x))
  have g := enlarge b (x:=x) trivial (fun j p e => p.2 (sx.2 j p.1 e))
  have k : size (fun z => B z ∨ z=x) = r :=
    (addPoint B x nx).trans ((apartOne P i a).trans n)
  apply Classical.byContradiction; intro s
  have e : y≠x := by intro c; subst y;exact s (G.refl x)
  have p : ¬(B y ∨ y=x) := by
    rintro (a'|a')
    · exact a'.2 (sy.2 y a'.1 (G.refl y))
    · exact e a'
  have v := enlarge g (x:=y) trivial (by
    rintro j (a'|rfl) t
    · exact a'.2 (sy.2 _ a'.1 t)
    · exact s (G.sym t))
  have t := capG _ v.inside v.sep
  rw [addPoint _ y p,k] at t
  omega

theorem privateCount (x : V) (d : deg G P x = 1 ∨ deg G P x = 2) :
    onS P (fun i => I (sole G P i x)) = 1 - I (deg G P x = 2) := by
  rw [onI]
  rcases d with e|e
  · have k : size (fun i => P i ∧ G.adj x i) = 1 := (degSize G P x).symm.trans e
    have t : size (fun i => P i ∧ sole G P i x) = size (fun i => P i ∧ G.adj x i) := by
      apply szEq;intro i
      refine ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,?_⟩⟩
      intro j p a
      apply Classical.byContradiction;intro ne
      have := size2 (P:=fun i => P i ∧ G.adj x i) ⟨p,a⟩ h ne
      omega
    simp [t,k,e,I]
  · have no (i : V) : ¬(P i ∧ sole G P i x) := by
      intro h
      have z : size (fun j => P j ∧ G.adj x j) ≤ 1 :=
        szLeOne fun u v a b => (h.2.2 u a.1 a.2).trans (h.2.2 v b.1 b.2).symm
      rw [degSize] at e;omega
    have t : size (fun i => P i ∧ sole G P i x) = 0 := by
      unfold size
      rw [eq (fun i => neg (no i)),const,Int.mul_zero]
    rw [t,pos e];omega

theorem exactDeficit (n : num V = r*r+1) (s : size P = r)
    (d : ∀ x, deg G P x = 1 ∨ deg G P x = 2) :
    onS P (fun i => r - size (sole G P i)) + 1 = size (fun x => deg G P x = 2) := by
  have e : onS P (fun i => size (sole G P i)) =
      num V - size (fun x => deg G P x = 2) := by
    unfold size
    rw [onSum]
    have t := eq (fun x => privateCount x (d x))
    rw [t,sub,const,Int.mul_one]
  rw [onSub,onConst,e,n,s]
  omega

theorem quota (p : Paint (complete V) F) (hr : 4 ≤ r)
    (colors : num C = r) (capF : ∀ i, cap (F i) (allV V) r) (j : C) (W : V → Prop) :
    vol (F j) W + 2*(r-1)*(size W-r) ≤ size W*size W := by
  have t (x : V) (w : W x) : sum (fun i => deg (F i) W x) = r+size W-1 := by
    have a : (complete V).e x = fun y => y≠x := by
      funext y;exact propext ⟨Ne.symm,Ne.symm⟩
    rw [degreeSum p,colors,pos w,Int.mul_one,a,onI]
    have := apartOne W x w
    omega
  have all : onS (allV C) (fun i => vol (F i) W) = size W*(r+size W-1) := by
    have z : onS (allV C) (fun i => vol (F i) W) = sum (fun i => vol (F i) W) := by
      unfold onS;apply eq;intro i;rw [pos (show allV C i from trivial),Int.one_mul]
    rw [z]
    unfold vol;rw [← onSum,onEq t,onConst]
  let U := fun i => allV C i ∧ i≠j
  have u : size U + 1 = r := (apartOne (allV C) j trivial).trans ((allSize C).trans colors)
  have z : onS U (fun _ => bd 1 r (size W)) ≤ onS U (fun i => vol (F i) W) :=
    onMono fun i _ => (turan _ _ 1 r (by omega) (by omega) (restrictCap (capF i) W)).1
  rw [cut (A:=U) (B:=fun i => i=j) (dropPoint (allV C) j trivial),onOne] at all
  rw [onConst,show size U = r-1 by omega] at z
  unfold bd at z
  grind

/-- Data forced by a bad colouring, with the inherited edge inequality on every subset. -/
structure Frame (G : Graph V) (P : V → Prop) (r : Int) : Prop where
  free : Free G (allV V) P
  order : size P = r
  cover12 : ∀ x, deg G P x = 1 ∨ deg G P x = 2
  few : size (fun x => deg G P x = 2) ≤ r
  rows : ∀ i, P i → clique G (sole G P i)
  limit : ∀ i, P i → size (sole G P i) ≤ r
  account : onS P (fun i => r - size (sole G P i)) + 1 = size (fun x => deg G P x = 2)
  localBound : ∀ W, vol G W + 2*(r-1)*(size W-r) ≤ size W*size W

theorem reduce (p : Paint (complete V) F) (hr : 4 ≤ r)
    (n : num V = r*r+1) (colors : num C = r) (capF : ∀ i, cap (F i) (allV V) r) :
    ∃ j P, Frame (F j) P r := by
  obtain ⟨j,P,h,s,d,u⟩ := picked p hr n colors capF
  have a := fun i (v : P i) => fullRow h (capF j) s v
  refine ⟨j,P,h,s,d,u,a,?_,exactDeficit n s d,quota p hr colors capF j⟩
  intro i v
  obtain ⟨k,kj⟩ := other colors (by omega) j
  exact capF k _ (fun _ _ => trivial) (different p (a i v) kj).sep
end FixGraph.Front
set_option pp.fullNames true in
#print axioms FixGraph.Front.reduce
