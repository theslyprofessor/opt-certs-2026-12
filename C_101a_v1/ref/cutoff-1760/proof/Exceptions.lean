import Line
noncomputable section
open Classical
namespace FixGraph.Front
set_option maxHeartbeats 2300000
variable {V : Type} [Space V]

/-- A cost of k per exceptional vertex. Pick one endpoint of each marked
edge to obtain the edge version. An endpoint need not be chosen twice. -/
theorem exceptionCost (G : Graph V) (W Z : V → Prop) (k r : Int) (hk : 1 ≤ k)
    (cl : NoLarge G (fun x => W x ∧ ¬ Z x) k) (ind : cap G W r) :
    size W * (3*k+1) - r * (k*(2*k+1)) ≤ vol G W + k*size Z := by
  suffices aux : ∀ l : Nat, size W ≤ (l:Int) →
      size W * (3*k+1) - r * (k*(2*k+1)) ≤ vol G W + k*size Z from
    aux (size W).toNat (by omega)
  intro l
  induction l using Nat.strongRecOn generalizing W Z r with
  | ind l ih =>
    intro lim
    have sub : ∀ B : V → Prop, (∀ x, B x → W x) → NoLarge G (fun x => B x ∧ ¬ Z x) k :=
      fun _ h _ j => cl _ (fun x a => ⟨h x (j x a).1,(j x a).2⟩)
    by_cases low : ∃ x, W x ∧ deg G W x ≤ k
    · obtain ⟨x,wx,hx⟩ := low
      obtain ⟨v,w,m⟩ := minOn (deg G W) (show ∃ x, W x from ⟨x,wx⟩)
      let A := fun u => W u ∧ G.adj v u
      let B := fun u => W u ∧ ¬G.adj v u
      have splitV : ∀ u, I (W u) = I (A u) + I (B u) := by
        intro u;by_cases h : G.adj v u <;> simp [A,B,h,I]
      have e : size A = deg G W v := (degSize _ _ _).symm
      have mx : size A ≤ k := by rw [e];exact Int.le_trans (m x wx) hx
      have mn : 1 ≤ size A := by
        have z := single (fun u => nn (A u)) v
        rw [pos (show A v from ⟨w,G.refl _⟩)] at z;exact z
      have b := cutSize splitV
      have bn := sz B
      have rest := ih (size B).toNat (by omega) B Z (r-1) (sub _ fun _ h => h.1)
        (capRemove w ind) (by omega)
      have cost : size A * size A ≤ onS A (deg G W) := by
        rw [←onConst A (size A)]
        apply onMono;intro u au;rw [e];exact m u au.1
      have extra : 0 ≤ onS A (deg G B) := nonneg fun _ => Int.mul_nonneg (nn _) (dn _ _ _)
      have z := Int.mul_nonneg (show 0≤k-size A by omega) (show 0≤2*k+1-size A by omega)
      have id : size W * (3*k+1) - r * (k*(2*k+1)) =
          size B * (3*k+1) - (r-1) * (k*(2*k+1)) + size A * size A -
          (k-size A)*(2*k+1-size A) := by rw [b];grind
      rw [id,volCut G splitV]
      omega
    by_cases big : ∃ x, W x ∧ Z x
    · obtain ⟨x,wx,hx⟩ := big
      let B := fun u => W u ∧ u ≠ x
      have z : ¬ B x := fun p => p.2 rfl
      have a : W = fun u => B u ∨ u=x := by
        funext u;apply propext;by_cases h : u=x <;> simp [B,h,wx]
      have p : size W = size B + 1 := by rw [a,addPoint B x z]
      have bs := sz B
      let Y := fun z => Z z ∧ z ≠ x
      have ay : size Y + 1 = size Z := apartOne Z x hx
      have smaller : NoLarge G (fun y => B y ∧ ¬ Y y) k := by
        intro T ht
        exact cl T fun y hy => ⟨(ht y hy).1.1,fun g => (ht y hy).2 ⟨g,(ht y hy).1.2⟩⟩
      have rest := ih (size B).toNat (by omega) B Y r smaller
        (fun P sm => ind P fun u h => (sm u h).1) (by omega)
      have degx : deg G W x = deg G B x + 1 := by rw [a,degAdd G z,pos (G.refl x)]
      rw [a,volAdd _ z,addPoint B x z,Int.add_mul,Int.one_mul]
      have m : k < deg G W x := Int.lt_of_not_ge fun t => low ⟨x,wx,t⟩
      rw [← ay,Int.mul_add k (size Y) 1,Int.mul_one]
      omega
    have done : NoLarge G W k :=
      fun A a => cl A fun x u => ⟨a x u,fun z => big ⟨x,a x u,z⟩⟩
    exact Int.le_trans (secant G W k r hk done ind)
      (Int.le_add_of_nonneg_right (Int.mul_nonneg (by omega) (sz Z)))
end FixGraph.Front
set_option pp.fullNames true in
#print axioms FixGraph.Front.exceptionCost
