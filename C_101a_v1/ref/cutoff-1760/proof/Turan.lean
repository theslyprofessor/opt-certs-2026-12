import Basic
noncomputable section
open Classical
namespace FixGraph
set_option maxHeartbeats 2000000
variable {V : Type} [Space V]

/- Reflexive adjacency. A diagonal contributes one to a closed degree. -/
structure Graph (V : Type) where
  adj : V → V → Prop
  refl : ∀ x, adj x x
  sym : ∀ {x y}, adj x y → adj y x

def cap (G : Graph V) (W : V → Prop) (r : Int) : Prop :=
  ∀ P : V → Prop, (∀ x, P x → W x) →
    (∀ x y, P x → P y → G.adj x y → x=y) → size P ≤ r

def deg (G : Graph V) (W : V → Prop) (x : V) := onS W (fun y => I (G.adj x y))
def vol (G : Graph V) (W : V → Prop) := onS W (deg G W)
def bd (q r m : Int) := (2*q+1)*m-q*(q+1)*r
structure Parts (G : Graph V) (W : V → Prop) (q : Int) : Prop where
  val : ∀ x, W x → deg G W x = q ∨ deg G W x = q+1
  link : ∀ x y z, W x → W y → W z → G.adj x y → G.adj y z → G.adj x z

variable {G : Graph V} {A W B : V → Prop}
theorem degSize (G : Graph V) (W : V → Prop) (x : V) :
    deg G W x = size (fun y => W y ∧ G.adj x y) := onI _ _
theorem dn (G : Graph V) (W : V → Prop) (x : V) : 0 ≤ deg G W x := by
  rw [degSize];apply sz
theorem cross (G : Graph V) (A B : V → Prop) :
    onS A (deg G B) = onS B (deg G A) := by
  unfold deg;rw [onSwap]
  apply onEq;intro y _;apply onEq;intro x _
  rw [show G.adj x y ↔ G.adj y x from ⟨G.sym,G.sym⟩]

theorem degCut (G : Graph V) (h : ∀ x, I (W x) = I (A x) + I (B x)) (v : V) :
    deg G W v = deg G A v + deg G B v := cut h _
theorem volCut (G : Graph V) (h : ∀ x, I (W x) = I (A x) + I (B x)) :
    vol G W = onS A (deg G W) + onS A (deg G B) + vol G B := by
  have z : onS B (deg G W) = onS B (fun x => deg G A x + deg G B x) :=
    onEq fun x _ => degCut G h x
  unfold vol
  rw [cut h,z,onAdd,cross G B A,Int.add_assoc]

theorem fromZero (P : V → Prop) (f : V → Int) (h : ∀ x, P x → 0 ≤ f x)
    (e : onS P f ≤ 0) (x : V) (hx : P x) : f x = 0 := by
  have g : onS P f ≤ onS P (fun _ => 0) := by simpa [onConst] using e
  exact (onSat h g x hx).symm

theorem degMax (G : Graph V) (A : V → Prop) (v : V) (h : size A = deg G A v)
    (y : V) (hy : A y) : G.adj v y := by
  have g : onS A (fun _ => 1) ≤ deg G A v := by rw [onConst,Int.mul_one,h];omega
  exact one.mp (onSat (fun z _ => by have := ind (G.adj v z);omega) g y hy)

theorem degZero (G : Graph V) (B : V → Prop) (v : V) (h : deg G B v = 0)
    (y : V) (hy : B y) : ¬ G.adj v y :=
  zero.mp (fromZero _ _ (fun z _ => nn (G.adj v z)) (Int.le_of_eq h) y hy)

theorem capRemove {v : V} {r : Int} (w : W v) (c : cap G W r) :
    cap G (fun x => W x ∧ ¬G.adj v x) (r-1) := by
  intro P hP hp
  have ne : ¬ P v := fun h => (hP v h).2 (G.refl v)
  have h := c (fun x => P x ∨ x=v)
    (by intro x hx;rcases hx with u|u;exact (hP x u).1;exact u.symm ▸ w)
    (by
      intro x y hx hy hg
      rcases hx with ax|ax <;> rcases hy with ay|ay
      · exact hp _ _ ax ay hg
      · subst y;exact False.elim ((hP x ax).2 (G.sym hg))
      · subst x;exact False.elim ((hP y ay).2 hg)
      · exact ax.trans ay.symm)
  rw [addPoint _ _ ne] at h;omega

theorem splits {v : V} (_wv : W v)
    (hmin : ∀ x, W x → deg G W v ≤ deg G W x)
    (ha : ∀ x, A x ↔ W x ∧ G.adj v x)
    (hb : ∀ x, B x ↔ W x ∧ ¬G.adj v x)
    (small : onS A (deg G W) ≤ size A * size A)
    (noc : onS A (deg G B) ≤ 0) (div : ∀ x, I (W x) = I (A x) + I (B x))
    {q : Int} (good : size A = q ∨ size A = q+1) (rest : Parts G B q) : Parts G W q := by
  have card : size A = deg G W v := (szEq ha).trans (degSize _ _ _).symm
  have aa : ∀ x, A x → deg G W x = size A := by
    intro x hx
    symm
    apply onSat (f:=fun _ => size A) (g:=deg G W) _ _ x hx
    · intro z hz;rw [card];exact hmin z ((ha z).mp hz).1
    · rw [onConst];exact small
  have ab (x) (hx : A x) := fromZero A (deg G B) (fun _ _ => dn _ _ _) noc x hx
  have apart (x y) (hx : A x) (hy : B y) := degZero _ _ _ (ab x hx) y hy
  have bb : ∀ y, B y → deg G W y = deg G B y := by
    intro y hy
    have z : deg G A y = onS A (fun _ => 0) :=
      onEq fun x hx => neg (fun h => apart x y hx hy (G.sym h))
    rw [degCut _ div,z,onConst,Int.mul_zero,Int.zero_add]
  have whole (x y) (hx : A x) (hy : A y) : G.adj x y := by
    have k := degCut G div x
    rw [ab x hx,aa x hx,Int.add_zero] at k
    exact degMax _ _ _ k y hy
  have casesW (x) (h : W x) : A x ∨ B x := by rw [ha,hb];grind
  constructor
  · intro x hx;rcases casesW x hx with a|b
    · rw [aa x a];exact good
    · rw [bb x b];exact rest.val x b
  · intro x y z wx wy wz hxy hyz
    rcases casesW y wy with a|b
    · have h1 : A x := (casesW x wx).resolve_right (fun t => apart _ _ a t (G.sym hxy))
      have h2 : A z := (casesW z wz).resolve_right (fun t => apart _ _ a t hyz)
      exact whole x z h1 h2
    · have h1 : B x := (casesW x wx).resolve_left (fun t => apart _ _ t b hxy)
      have h2 : B z := (casesW z wz).resolve_left (fun t => apart _ _ t b (G.sym hyz))
      exact rest.link x y z h1 b h2 hxy hyz

theorem convex (z q : Int) :
    (2*q+1)*z - q*(q+1) ≤ z*z ∧
    (z*z ≤ (2*q+1)*z - q*(q+1) → z=q ∨ z=q+1) := by
  have fact : z*z - ((2*q+1)*z-q*(q+1)) = (z-q)*(z-q-1) := by grind
  by_cases h : z<q
  · have := Int.mul_pos_of_neg_of_neg (show z-q < 0 by omega) (show z-q-1 < 0 by omega)
    omega
  by_cases h' : z>q+1
  · have := Int.mul_pos (show 0 < z-q by omega) (show 0 < z-q-1 by omega)
    omega
  have z0 : z-q=0 ∨ z-q-1=0 := by omega
  rcases z0 with e|e <;> rw [e] at fact <;> simp at fact <;> omega

theorem turan (G : Graph V) (W : V → Prop) (q r : Int) (hq : 1 ≤ q)
    (hr : 0 ≤ r) (c : cap G W r) :
    bd q r (size W) ≤ vol G W ∧ (vol G W ≤ bd q r (size W) → Parts G W q) := by
  suffices h : ∀ u : Nat, r ≤ (u:Int) →
      bd q r (size W) ≤ vol G W ∧ (vol G W ≤ bd q r (size W) → Parts G W q) from
    h r.toNat (by omega)
  intro u
  induction u using Nat.strongRecOn generalizing r W with
  | ind l ih =>
    intro hu
    by_cases he : ∃ x, W x
    · obtain ⟨v,w,m⟩ := minOn (deg G W) he
      have rpos := c (fun x => x=v) (by intro x e;subst x;exact w)
        (by intro x y a b _;exact a.trans b.symm)
      rw [show size (fun x => x=v) = 1 from sing v] at rpos
      let A := fun x => W x ∧ G.adj v x
      let B := fun x => W x ∧ ¬G.adj v x
      have div : ∀ x, I (W x) = I (A x) + I (B x) := by
        intro x;by_cases hv : G.adj v x <;> simp [A,B,hv,I]
      have hB : cap G B (r-1) := capRemove w c
      obtain ⟨lb,ib⟩ := ih (l-1) (by omega) B (r-1) (by omega) hB (by omega)
      have card : size A = deg G W v := (degSize _ _ _).symm
      have price : size A * size A ≤ onS A (deg G W) := by
        rw [← onConst]
        apply onMono;intro x hx;rw [card];exact m x hx.1
      have cross0 : 0 ≤ onS A (deg G B) := by
        show 0 ≤ sum _
        exact nonneg (fun x => Int.mul_nonneg (nn _) (dn _ _ _))
      have id : bd q r (size W) = (2*q+1)*size A-q*(q+1)+bd q (r-1) (size B) := by
        rw [cutSize div];unfold bd;grind
      rw [volCut G div,id]
      have aux := convex (size A) q
      constructor
      · omega
      · intro hh
        exact splits (A:=A) (B:=B) w m (fun _ => Iff.rfl) (fun _ => Iff.rfl)
          (by omega) (by omega) div (aux.2 (by omega)) (ib (by omega))
    · have zz (x) : ¬W x := fun w => he ⟨x,w⟩
      have e : size W = 0 := by simp [size,zz,I,const]
      have le := Int.mul_nonneg (Int.mul_nonneg (show 0 ≤ q by omega)
        (show 0 ≤ q+1 by omega)) hr
      have vv : 0 ≤ vol G W := nonneg (fun x => Int.mul_nonneg (nn _) (dn _ _ _))
      constructor
      · unfold bd;rw [e,Int.mul_zero];omega
      · intro _; exact ⟨fun x hx => False.elim (zz x hx),fun x _ _ hx => False.elim (zz x hx)⟩

end FixGraph
