import Moments
noncomputable section
open Classical
namespace FixGraph
set_option maxHeartbeats 1800000
variable {V C : Type} [Space V] [Space C]

/-- Compare the second moments of the holes at vertices and at colors. -/
theorem compareEnergy (q m n e x : Int)
    (nn : 0 ≤ n) (byPoint : m*m ≤ n*x)
    (intersections : q*(q*x)+e ≤ m*m) :
    (q*q)*(m*m)+n*e ≤ n*(m*m) := by
  have a := Int.mul_le_mul_of_nonneg_left byPoint (square q)
  have b := Int.mul_le_mul_of_nonneg_left intersections nn
  rw [Int.mul_add] at b
  have h : q*q*(n*x) = n*(q*(q*x)) := by grind
  omega

theorem cancelPos {a b t : Int} (h : 0 < t) (u : a*t ≤ b*t) : a ≤ b := by
  apply Int.le_of_not_gt;intro ne
  have v := Int.mul_pos (show 0 < a-b by omega) h
  rw [Int.sub_mul] at v
  omega

theorem consequences (q m n s e b : Int)
    (mp : 0 < m) (nn : 0 ≤ n)
    (sn : 0 ≤ s) (bn : 0 ≤ b)
    (key : q*q*(m*m) + n*e ≤ n*(m*m))
    (ge : q*m ≤ e) (cs : m*m ≤ s*e) (enough : 2*m ≤ q*b) :
    q*q*s ≤ n*(s-1) ∧ q*q*b ≤ n*(b-2) := by
  constructor
  · have a := Int.mul_le_mul_of_nonneg_left key sn
    have c := Int.mul_le_mul_of_nonneg_left cs nn
    apply cancelPos (Int.mul_pos mp mp)
    have f : s*(q*q*(m*m) + n*e) = q*q*s*(m*m) + n*(s*e) := by grind
    have g : n*(s-1)*(m*m) = s*(n*(m*m))-n*(m*m) := by grind
    omega
  · have a := Int.mul_le_mul_of_nonneg_left key bn
    have c := Int.mul_le_mul_of_nonneg_right enough (show 0 ≤ m by omega)
    have d := Int.mul_le_mul_of_nonneg_left ge bn
    have mid : 2*(m*m) ≤ b*e := by
      rw [Int.mul_assoc] at c
      have l : q*b*m = b*(q*m) := by grind
      omega
    have k := Int.mul_le_mul_of_nonneg_left mid nn
    apply cancelPos (Int.mul_pos mp mp)
    have f : b*(q*q*(m*m) + n*e) = q*q*b*(m*m) + n*(b*e) := by grind
    have g : n*(b-2)*(m*m) = b*(n*(m*m))-n*(2*(m*m)) := by grind
    omega

theorem System.momentBound (S : System V C) {x : V} (wx : S.W x) (rx : S.repeats x) :
    S.q*S.q*num C ≤ size S.carriers*(num C-1) ∧
    S.q*S.q*S.twice ≤ size S.carriers*(S.twice-2) := by
  have m : 0 < S.z := by
    obtain ⟨i,bi⟩ := rx
    exact Int.lt_of_lt_of_le (Int.mul_pos (show 0<S.q from S.hq)
      (show 0<S.q+1 by have := S.hq;omega)) (S.bounds wx bi).1
  have b := (S.repair wx rx).1
  have qp := S.hq
  have sm := (szNum (allV C))
  have ns := sz (allV C)
  refine consequences S.q S.z (size S.carriers) (num C) S.energy S.twice
    m (sz _) (by omega) (by omega)
    (compareEnergy _ _ _ _ _ (sz _) S.carrierCS S.h2) S.gap S.colorCS ?_
  have a := mono S.bill
  rw [mul,mul] at a;exact a

theorem regularMoments (H D : Edges V) (G : C → Graph V) (W : V → Prop) (q r : Int)
    (hq : 1 ≤ q) (hr : 1 ≤ r) (order : num V = (q+1)*r)
    (reg : ∀ x, degree H x = num C*q)
    (core : ∀ x y, H.e x y → W x ∨ W y)
    (extra : ∀ x y, D.e x y → ¬W x ∧ ¬W y)
    (paint : Paint (union H D) G) (alpha : ∀ i, cap (G i) (allV V) r)
    (blocked : ¬Resolves H C (q+1)) :
    q*q*num C ≤ size (centers H D)*(num C-1) ∧
    q*q*twiceEdges D ≤ size (centers H D)*(twiceEdges D-2) := by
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
  have incl : size S.carriers ≤ size (centers H D) := by
    apply sizeMono
    intro v hv
    obtain ⟨w,i,b⟩ := hv
    obtain ⟨y,z,t,u,ne,a,c⟩ := degTwo b
    have f : (union H D).e y z := (paint.support y z ne).mp ⟨i,S.forced w t u a c⟩
    have dyz : D.e y z := Or.resolve_left f (fun h => u ((core y z h).resolve_left t))
    have n : v ≠ y := fun e => t (e ▸ w)
    have m : v ≠ z := fun e => u (e ▸ w)
    exact ⟨y,z,dyz,(noExtra extra v y (.inl w)).mp ((paint.support v y n).mp ⟨i,a⟩),
      (noExtra extra v z (.inl w)).mp ((paint.support v z m).mp ⟨i,c⟩)⟩
  obtain ⟨a,b⟩ := S.momentBound wx rx
  have d := (S.repair wx rx).1
  have p : 1 ≤ num C := by
    obtain ⟨i,_⟩ := rx
    exact Int.le_trans (notEmpty (P:=allV C) (x:=i) trivial) (szNum _)
  have h0 := S.hq
  rw [← price]
  exact ⟨Int.le_trans a (Int.mul_le_mul_of_nonneg_right incl (by omega)),
    Int.le_trans b (Int.mul_le_mul_of_nonneg_right incl (by omega))⟩

/-- Strengthened simultaneous lower bounds. All inputs are graphs, a coloring,
the allowed support, and the numerical assumptions. -/
theorem repair_strong (H D : Edges V) (G : C → Graph V) (T : V → Prop) (a r : Int)
    (ha : 2 ≤ a) (hr : 1 ≤ r) (order : num V = a*r)
    (reg : ∀ x, degree H x = num C*(a-1))
    (indep : ∀ x y, T x → T y → ¬ H.e x y)
    (inside : ∀ x y, D.e x y → T x ∧ T y)
    (paint : Paint (union H D) G) (alpha : ∀ i, cap (G i) (allV V) r)
    (blocked : ¬Resolves H C a) :
    2*a ≤ twiceEdges D ∧
    (a-1)*(a-1)*num C ≤ size (centers H D)*(num C-1) ∧
    (a-1)*(a-1)*twiceEdges D ≤ size (centers H D)*(twiceEdges D-2) := by
  have h : a-1+1 = a := by omega
  have c (x y) (e : H.e x y) : outside T x ∨ outside T y := by
    by_cases t : T x
    · exact .inr (fun u => indep _ _ t u e)
    · exact .inl t
  have d (x y) (e : D.e x y) : ¬outside T x ∧ ¬outside T y :=
    ⟨fun b => b (inside x y e).1,fun b => b (inside x y e).2⟩
  have ans := regularMoments H D G (outside T) (a-1) r (by omega) hr (by rw [h,order])
    reg c d paint alpha (by rw [h];exact blocked)
  exact ⟨(repair_bound H D G T a r ha hr order reg indep inside paint alpha blocked).1,ans⟩

end FixGraph
set_option pp.fullNames true in
#check FixGraph.repair_strong
set_option pp.fullNames true in
#print axioms FixGraph.repair_strong
set_option pp.fullNames true in
#print axioms FixGraph.System.h2
