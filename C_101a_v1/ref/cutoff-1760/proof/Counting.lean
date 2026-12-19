import Strong
noncomputable section
open Classical
namespace FixGraph
set_option maxHeartbeats 2000000
variable {A B : Type}

theorem appN {l k : List A} (u : l.Nodup) (v : k.Nodup)
    (d : ∀ x, x ∈ l → x ∉ k) : (l++k).Nodup := by
  induction l with
  | nil => exact v
  | cons x l ih =>
    obtain ⟨ne,t⟩ := List.nodup_cons.mp u
    apply List.nodup_cons.mpr
    refine ⟨?_,ih t (fun a h => d a (by simp [h]))⟩
    simp [ne,d x (by simp)]

theorem mapN {l : List A} (u : l.Nodup) (f : A → B) (inj : ∀ x y, f x=f y → x=y) :
    (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons x l ih =>
    obtain ⟨ne,t⟩ := List.nodup_cons.mp u
    apply List.nodup_cons.mpr
    refine ⟨?_,ih t⟩
    intro h
    obtain ⟨y,hy,b⟩ := List.mem_map.mp h
    exact ne (inj y x b ▸ hy)

instance finS (n : Nat) : Space (Fin n) where
  points := List.finRange n
  unique := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.finRange_succ];apply List.nodup_cons.mpr
      exact ⟨by simp;intro x;exact Fin.succ_ne_zero x,
        mapN ih Fin.succ (by intro i j e;exact Fin.ext (Nat.succ.inj (congrArg Fin.val e)))⟩
  complete x := List.mem_finRange x

theorem finNum (n : Nat) : num (Fin n) = n := by
  change (List.finRange n).length = (n:Int)
  simp

variable [Space A] [Space B]
instance plusS : Space (Sum A B) where
  points := (Space.points (V:=A)).map Sum.inl ++ (Space.points (V:=B)).map Sum.inr
  unique := appN (mapN Space.unique _ (by simp)) (mapN Space.unique _ (by simp)) (by simp)
  complete := by intro x;cases x <;> simp [Space.complete]

instance optionS : Space (Option A) where
  points := none :: (Space.points (V:=A)).map some
  unique := List.nodup_cons.mpr ⟨by simp,mapN Space.unique _ (by simp)⟩
  complete := by intro x;cases x <;> simp [Space.complete]

def pairs (l : List A) (k : List B) : List (A × B) :=
  l.flatMap (fun x => k.map (Prod.mk x))
omit [Space A] [Space B] in
theorem memP (l : List A) (k : List B) (z : A × B) :
    z ∈ pairs l k ↔ z.1 ∈ l ∧ z.2 ∈ k := by
  rcases z with ⟨x,y⟩;simp [pairs]

omit [Space A] [Space B] in
theorem pairsN {l : List A} {k : List B} (u : l.Nodup) (v : k.Nodup) :
    (pairs l k).Nodup := by
  induction l with
  | nil => simp [pairs]
  | cons x l ih =>
    obtain ⟨ne,t⟩ := List.nodup_cons.mp u
    apply appN (mapN v (Prod.mk x) (by simp)) (ih t)
    intro z h e
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp h
    exact ne ((memP l k (x,y)).mp e).1

instance prodS : Space (A × B) where
  points := pairs Space.points Space.points
  unique := pairsN Space.unique Space.unique
  complete z := (memP _ _ z).mpr ⟨Space.complete _,Space.complete _⟩

theorem optionNum : num (Option A) = num A+1 := by
  change ((none::(Space.points (V:=A)).map some).length:Int) = _;simp [num]
theorem plusNum : num (Sum A B) = num A + num B := by
  change (((Space.points (V:=A)).map (Sum.inl (β:=B)) ++ (Space.points (V:=B)).map Sum.inr).length:Int) = _;simp [num]
theorem prodNum : num (A × B) = num A * num B := by
  have e (l : List A) (k : List B) : (pairs l k).length = l.length*k.length := by
    unfold pairs;induction l with
    | nil => simp
    | cons x l ih => simp [ih,Nat.add_mul,Nat.add_comm]
  change ((pairs (Space.points (V:=A)) (Space.points (V:=B))).length:Int) = _;simp [num,e]

/-- Cardinality of a fiber via a bijective parametrization. -/
theorem counted (P : A → Prop) (f : B → A) (hit : ∀ b, P (f b))
    (unique : ∀ u v, f u=f v → u=v) (full : ∀ a, P a → ∃ b, f b=a) :
    size P = num B := by
  have k (x : A) : I (P x) = sum (fun b => I (x=f b)) := by
    by_cases p : P x
    · obtain ⟨v,rfl⟩ := full x p
      rw [pos p,←sing v]
      apply eq;intro b
      rw [show b=v ↔ f v=f b from ⟨fun e => by rw [e],fun e => (unique _ _ e).symm⟩]
    · have e (b : B) : x ≠ f b := fun g => p (g.symm ▸ hit b)
      simp [I,e,p,const]
  have a := eq k
  rw [swap] at a
  simp only [sing,const,Int.mul_one] at a
  exact a
end FixGraph
