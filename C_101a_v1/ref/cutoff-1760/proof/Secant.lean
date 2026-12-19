import PrivateRows
noncomputable section
open Classical
namespace FixGraph.Front
set_option maxHeartbeats 2400000
variable {V : Type} [Space V]

def NoLarge (G : Graph V) (W : V → Prop) (k : Int) : Prop :=
  ∀ A, (∀ x, A x → W x) → (∀ x y, A x → A y → G.adj x y) → size A ≤ k

variable {G : Graph V} {W A : V → Prop} {k r : Int}

def gift (G : Graph V) (W A : V → Prop) (k : Int) (x i : V) : Int :=
  I (sole G A i x) * (2*k+1-deg G W i)

theorem payment (h : Best G W A) (hk : 1 ≤ k)
    (lo : ∀ x, W x → k+1 ≤ deg G W x) (hi : ∀ x, W x → deg G W x ≤ 2*k+1)
    (x : V) (wx : W x) :
    3*k+1 - deg G W x ≤ k * deg G A x + onS A (gift G W A k x) := by
  obtain ⟨i,ai,t⟩ := bestCovers h wx
  have pay (j : V) : 0 ≤ I (A j) * gift G W A k x j := by
    by_cases a : A j
    · exact Int.mul_nonneg (nn _) (Int.mul_nonneg (nn _) (by have := hi j (h.inside _ a);omega))
    · rw [neg a,Int.zero_mul];omega
  by_cases s : sole G A i x
  · have b := single pay i
    change I (A i) * gift G W A k x i ≤ onS A (gift G W A k x) at b
    rw [pos ai,gift,pos s,Int.one_mul,Int.one_mul] at b
    have p : 1 ≤ deg G A x := by
      have u := single (fun j => Int.mul_nonneg (nn (A j)) (nn (G.adj x j))) i
      rwa [pos ai,pos t,Int.one_mul] at u
    have := (rowExchange h ai wx s).1
    have b' := Int.mul_le_mul_of_nonneg_left p (show 0≤k by omega)
    omega
  · have two : 2 ≤ deg G A x := by
      rw [degSize]
      apply Classical.byContradiction
      intro n
      exact s ⟨t,fun j aj v => Classical.byContradiction fun ne =>
        n (size2 (x:=j) (y:=i) ⟨aj,v⟩ ⟨ai,t⟩ ne)⟩
    have z : 0 ≤ onS A (gift G W A k x) := nonneg pay
    have b := Int.mul_le_mul_of_nonneg_left two (show 0≤k by omega)
    have := lo x wx
    omega

theorem tally (h : Best G W A) (hk : 1 ≤ k) (cl : NoLarge G W k)
    (lo : ∀ x, W x → k+1 ≤ deg G W x) (hi : ∀ x, W x → deg G W x ≤ 2*k+1) :
    size W * (3*k+1) - size A * (k*(2*k+1)) ≤ vol G W := by
  have b := onMono (P:=W) (f:=fun x => 3*k+1 - deg G W x)
    (g:=fun x => k*deg G A x + onS A (gift G W A k x)) (payment h hk lo hi)
  rw [onSub,onConst,onAdd,onMul,cross G W A,onSwap W A (gift G W A k)] at b
  have capPay : onS A (fun i => k * deg G W i + onS W (fun x => gift G W A k x i)) ≤
      onS A (fun _ => k * (2*k+1)) := by
    apply onMono
    intro i ai
    have z := cl (fun x => W x ∧ sole G A i x) (fun _ hx => hx.1)
      (fun x y a c => (rowExchange h ai a.1 a.2).2 y c.1 c.2)
    have p : onS W (fun x => gift G W A k x i) =
        size (fun x => W x ∧ sole G A i x) * (2*k+1-deg G W i) := by
      rw [← onI];unfold gift onS
      rw [← mulR];apply eq;intro x;exact (Int.mul_assoc _ _ _).symm
    rw [p]
    have m := Int.mul_le_mul_of_nonneg_right z
      (show 0 ≤ 2*k+1-deg G W i by have := hi i (h.inside _ ai);omega)
    rw [Int.mul_sub k (2*k+1)] at m
    omega
  rw [onAdd,onMul,onConst] at capPay
  unfold vol
  omega

/-- Closed degrees. Subtract the order on both sides for twice the ordinary edge count. -/
theorem secant (G : Graph V) (W : V → Prop) (k r : Int) (hk : 1 ≤ k)
    (cl : NoLarge G W k) (ind : cap G W r) :
    size W * (3*k+1) - r * (k*(2*k+1)) ≤ vol G W := by
  suffices aux : ∀ l : Nat, size W ≤ (l:Int) →
      size W * (3*k+1) - r * (k*(2*k+1)) ≤ vol G W from
    aux (size W).toNat (by omega)
  intro l
  induction l using Nat.strongRecOn generalizing W r with
  | ind l ih =>
    intro lim
    have sub : ∀ B, (∀ x, B x → W x) → NoLarge G B k :=
      fun _ h _ j => cl _ (fun x a => h x (j x a))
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
      have rest := ih (size B).toNat (by omega) B (r-1) (sub _ fun _ h => h.1)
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
    by_cases big : ∃ x, W x ∧ 2*k+1 < deg G W x
    · obtain ⟨x,wx,hx⟩ := big
      let B := fun u => W u ∧ u ≠ x
      have z : ¬ B x := fun p => p.2 rfl
      have a : W = fun u => B u ∨ u=x := by
        funext u;apply propext;by_cases h : u=x <;> simp [B,h,wx]
      have p : size W = size B + 1 := by rw [a,addPoint B x z]
      have bs := sz B
      have rest := ih (size B).toNat (by omega) B r (sub _ fun _ h => h.1)
        (fun P sm => ind P fun u h => (sm u h).1) (by omega)
      have degx : deg G W x = deg G B x + 1 := by rw [a,degAdd G z,pos (G.refl x)]
      rw [a,volAdd _ z,addPoint B x z,Int.add_mul,Int.one_mul]
      omega
    obtain ⟨A,h⟩ := existsBest G W
    have p := tally h hk cl (fun u hu => by
      have e : ¬deg G W u ≤ k := fun e => low ⟨u,hu,e⟩;omega)
      (fun u hu => Int.le_of_not_gt fun e => big ⟨u,hu,e⟩)
    have m := Int.mul_le_mul_of_nonneg_right (ind A h.inside h.sep)
      (show 0 ≤ k*(2*k+1) from Int.mul_nonneg (by omega) (by omega))
    omega
end FixGraph.Front
set_option pp.fullNames true in
#print axioms FixGraph.Front.secant
