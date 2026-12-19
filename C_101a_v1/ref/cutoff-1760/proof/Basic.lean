import Init
noncomputable section
open Classical
namespace FixGraph
set_option maxHeartbeats 1500000

class Space (V : Type) where
  points : List V
  unique : points.Nodup
  complete : ∀ x, x ∈ points

variable {V U : Type}
def acc (f : V → Int) : List V → Int
 | [] => 0
 | v::vs => f v + acc f vs

def sum [Space V] (f : V → Int) : Int := acc f Space.points
def I (P : Prop) : Int := if P then 1 else 0
def size [Space V] (P : V → Prop) := sum (fun x => I (P x))
def num (V : Type) [Space V] : Int := (Space.points (V:=V)).length
theorem pos {P : Prop} (h : P) : I P = 1 := if_pos h
theorem neg {P : Prop} (h : ¬P) : I P = 0 := if_neg h
theorem ind (P : Prop) : I P = 0 ∨ I P = 1 := by unfold I; split <;> simp
theorem nn (P : Prop) : 0 ≤ I P := by have := ind P; omega
theorem one {P : Prop} : I P = 1 ↔ P := by unfold I; split <;> simp_all
theorem zero {P : Prop} : I P = 0 ↔ ¬P := by unfold I; split <;> simp_all
theorem both (P Q : Prop) : I (P ∧ Q) = I P * I Q := by
  by_cases h : P <;> simp [I,h]
variable [Space V] [Space U]

theorem add (f g : V → Int) :
    sum (fun x => f x + g x) = sum f + sum g := by
  unfold sum
  induction (Space.points (V:=V)) with
  | nil => simp [acc]
  | cons a l ih => simp only [acc,ih];omega

theorem sub (f g : V → Int) :
    sum (fun x => f x - g x) = sum f - sum g := by
  unfold sum
  induction (Space.points (V:=V)) with
  | nil => simp [acc]
  | cons a l ih => simp only [acc,ih];omega

theorem mul (c : Int) (f : V → Int) : sum (fun x => c * f x) = c * sum f := by
  unfold sum
  induction (Space.points (V:=V)) with
  | nil => simp [acc]
  | cons a l ih => simp only [acc,ih,Int.mul_add]

theorem mulR (f : V → Int) (c : Int) : sum (fun x => f x * c) = sum f * c := by
  simp only [Int.mul_comm _ c,mul]

theorem const (c : Int) : sum (fun _ : V => c) = num V * c := by
  unfold sum num
  induction (Space.points (V:=V)) with
  | nil => simp [acc]
  | cons a l ih => simp [acc,ih,Int.add_mul];omega

theorem eq {f g : V → Int} (h : ∀ x, f x = g x) : sum f = sum g :=
  congrArg sum (funext h)
theorem mono {f g : V → Int} (h : ∀ x, f x ≤ g x) : sum f ≤ sum g := by
  unfold sum
  induction (Space.points (V:=V)) with
  | nil => simp [acc]
  | cons a l ih => simp only [acc];have := h a;omega

theorem swap (f : V → U → Int) :
    sum (fun x => sum (f x)) = sum (fun y => sum (fun x => f x y)) := by
  change acc (fun x => sum (f x)) (Space.points (V:=V)) = sum (fun y => acc (fun x => f x y) Space.points)
  induction (Space.points (V:=V)) with
  | nil => simp [acc,const]
  | cons a l ih => simp only [acc,ih,add]

theorem sing (v : V) : sum (fun x => I (x = v)) = 1 := by
  have aux : ∀ l : List V, l.Nodup → acc (fun x => I (x = v)) l = I (v ∈ l) := by
    intro l
    induction l with
    | nil => simp [acc,I]
    | cons a l ih =>
      intro h
      have hp := List.nodup_cons.mp h
      rw [acc,ih hp.2]
      by_cases e : a = v
      · subst a; simp [I,hp.1]
      · simp [I,e,Ne.symm e]
  exact (aux Space.points Space.unique).trans (pos (Space.complete v))

theorem strict {f g : V → Int} (h : ∀ x, f x ≤ g x)
    (v : V) (hv : f v < g v) : sum f < sum g := by
  have k : sum (fun x => f x + I (x = v)) ≤ sum g := by
    apply mono;intro x
    by_cases hx : x = v
    · subst x;rw [pos rfl];omega
    · rw [neg hx];have := h x;omega
  rw [add,sing] at k; omega

theorem sat {f g : V → Int} (h : ∀ x, f x ≤ g x)
    (h' : sum g ≤ sum f) (x : V) : f x = g x := by
  have := h x
  apply Classical.byContradiction; intro bad
  have := strict h x (by omega)
  omega

theorem single {f : V → Int} (h : ∀ x, 0 ≤ f x) (v : V) : f v ≤ sum f := by
  have le : sum (fun x => I (x = v)* f v) ≤ sum f := by
    apply mono;intro x
    by_cases hx : x = v
    · subst x;rw [pos rfl,Int.one_mul];omega
    · rw [neg hx,Int.zero_mul];exact h x
  rw [mulR,sing,Int.one_mul] at le
  exact le

theorem nonneg {f : V → Int} (h : ∀ x, 0 ≤ f x) : 0 ≤ sum f := by
  have a : sum (fun _ : V => (0:Int)) ≤ sum f := mono h
  simpa only [const,Int.mul_zero] using a

theorem sz (P : V → Prop) : 0 ≤ size P := nonneg fun _ => nn _
theorem someP {P : V → Prop} (h : size P > 0) : ∃ x, P x := by
  apply Classical.byContradiction; intro bad
  have z : size P = sum (fun _ : V => (0:Int)) := eq (fun x => neg (fun hx => bad ⟨x,hx⟩))
  rw [const,Int.mul_zero] at z;omega

theorem sizeMono {P Q : V → Prop} (h : ∀ v, P v → Q v) : size P ≤ size Q := by
  apply mono;intro v
  by_cases hp : P v
  · rw [pos hp,pos (h v hp)];omega
  · rw [neg hp];exact nn _
theorem szNum (P : V → Prop) : size P ≤ num V := by
  have h : size P ≤ sum (fun _ : V => (1:Int)) := by
    apply mono;intro x;have := ind (P x);omega
  simpa [const] using h

theorem addPoint (P : V → Prop) (v : V) (h : ¬P v) :
    size (fun x => P x ∨ x=v) = size P + 1 := by
  have k : size (fun x => P x ∨ x=v) = sum (fun x => I (P x) + I (x=v)) := by
    apply eq;intro x;by_cases he : x=v
    · subst x;simp [I,h]
    · simp [I,he]
  rw [k,add,sing];rfl

theorem size2 {P : V → Prop} {x y : V} (a : P x) (b : P y) (e : x ≠ y) :
    2 ≤ size P := by
  have l : size (fun z => z=x ∨ z=y) ≤ size P := by
    apply sizeMono;intro v hv;rcases hv with h|h <;> subst v <;> assumption
  rw [addPoint (fun z => z=x) y (Ne.symm e)] at l
  unfold size at l ⊢
  rw [sing] at l;omega

end FixGraph

namespace FixGraph
open Classical
variable {V U : Type} [Space V] [Space U]
def onS (P : V → Prop) (f : V → Int) := sum (fun x => I (P x) * f x)
theorem onEq {P : V → Prop} {f g : V → Int} (h : ∀ x, P x → f x = g x) :
    onS P f = onS P g := by
  apply eq;intro x
  by_cases p : P x
  · rw [h x p]
  · simp [neg p]
theorem onMono {P : V → Prop} {f g : V → Int} (h : ∀ x, P x → f x ≤ g x) :
    onS P f ≤ onS P g := by
  apply mono;intro x
  by_cases p : P x
  · simpa [pos p] using h x p
  · simp [neg p]
theorem onSat {P : V → Prop} {f g : V → Int} (h : ∀ x, P x → f x ≤ g x)
    (hh : onS P g ≤ onS P f) (x : V) (hx : P x) : f x = g x := by
  have k : ∀ v, I (P v) * f v ≤ I (P v) * g v := by
    intro v
    by_cases p : P v
    · simpa [pos p] using h v p
    · simp [neg p]
  simpa [pos hx] using sat k hh x
theorem onConst (P : V → Prop) (c : Int) : onS P (fun _ => c) = size P * c := mulR _ _
theorem onAdd (P : V → Prop) (f g : V → Int) :
    onS P (fun x => f x + g x) = onS P f + onS P g := by
  simp only [onS,Int.mul_add,add]
theorem onSub (P : V → Prop) (f g : V → Int) :
    onS P (fun x => f x - g x) = onS P f - onS P g := by
  simp only [onS,Int.mul_sub,sub]
theorem onMul (P : V → Prop) (f : V → Int) (c : Int) :
    onS P (fun x => c * f x) = c * onS P f := by
  unfold onS
  rw [← mul];apply eq;intro x;grind
theorem onI (P Q : V → Prop) : onS P (fun x => I (Q x)) = size (fun x => P x ∧ Q x) := by
  simp only [size,onS,both]
theorem onSwap (P : V → Prop) (Q : U → Prop) (f : V → U → Int) :
    onS P (fun x => onS Q (f x)) = onS Q (fun y => onS P (fun x => f x y)) := by
  unfold onS
  simp only [← mul]
  rw [swap]
  apply eq;intro y;apply eq;intro x;grind
theorem onSum (P : V → Prop) (f : V → U → Int) :
    onS P (fun x => sum (f x)) = sum (fun i => onS P (fun x => f x i)) := by
  unfold onS
  simp only [← mul]
  rw [swap]
theorem cut {P A B : V → Prop} (h : ∀ x, I (P x) = I (A x) + I (B x)) (f : V → Int) :
    onS P f = onS A f + onS B f := by
  unfold onS;rw [←add];apply eq;intro x;rw [h,Int.add_mul]
theorem cutSize {P A B : V → Prop} (h : ∀ x, I (P x) = I (A x) + I (B x)) :
    size P = size A + size B := by
  unfold size;rw [←add];exact eq h

theorem szEq {P Q : V → Prop} (h : ∀ v, P v ↔ Q v) : size P = size Q := by
  apply eq;intro v;rw [h]
theorem szLeOne {P : V → Prop} (h : ∀ x y, P x → P y → x=y) : size P ≤ 1 := by
  by_cases p : 0 < size P
  · obtain ⟨v,hv⟩ := someP p
    have a : size P ≤ size (fun x => x=v) := sizeMono fun x hx => h x v hx hv
    exact Int.le_trans a (Int.le_of_eq (sing v))
  · omega
theorem onOne (v : V) (f : V → Int) : onS (fun x => x=v) f = f v := by
  have a : onS (fun x => x=v) f = onS (fun x => x=v) (fun _ => f v) :=
    onEq fun x hx => congrArg f hx
  rw [a,onConst,show size (fun x => x=v)=1 from sing v,Int.one_mul]
theorem minOn {P : V → Prop} (f : V → Int) (h : ∃ v, P v) :
    ∃ v, P v ∧ ∀ x, P x → f v ≤ f x := by
  obtain ⟨v,hv⟩ := h
  have aux (l : List V) : ∃ u, P u ∧ ∀ x, x ∈ l → P x → f u ≤ f x := by
    induction l with
    | nil => exact ⟨v,hv,by simp⟩
    | cons a l ih =>
      obtain ⟨u,hu,hl⟩ := ih
      by_cases p : P a ∧ f a < f u
      · refine ⟨a,p.1,?_⟩
        intro x hx hxP
        rcases List.mem_cons.mp hx with hx|hx
        · subst x;omega
        · have := hl x hx hxP;omega
      · refine ⟨u,hu,?_⟩
        intro x hx hxP
        rcases List.mem_cons.mp hx with hx|hx
        · subst x;have : ¬ f a < f u := fun h => p ⟨hxP,h⟩;omega
        · exact hl x hx hxP
  obtain ⟨u,hu,he⟩ := aux Space.points
  exact ⟨u,hu,fun x => he x (Space.complete x)⟩

end FixGraph
