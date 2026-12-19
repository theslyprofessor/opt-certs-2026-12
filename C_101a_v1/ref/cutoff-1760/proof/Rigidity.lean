import Count
noncomputable section
open Classical
namespace FixGraph
set_option maxHeartbeats 2000000
variable {V C : Type} [Space V] [Space C]

theorem thin {P Q : V → Prop} (sub : ∀ x, P x → Q x)
    {f : V → Int} (nnf : ∀ x, Q x → 0 ≤ f x) : onS P f ≤ onS Q f := by
  apply mono;intro x
  by_cases h : P x
  · rw [pos h,pos (sub x h)];omega
  by_cases r : Q x
  · simp [neg h,pos r,nnf x r]
  · simp [neg h,neg r]

namespace System
variable (D : System V C)
def repeats (x : V) := ∃ i : C, 2 ≤ D.load i x
def carriers (x : V) := D.W x ∧ D.repeats x

theorem overPay {x : V} (wx : D.W x) (i : C) (p : 2 ≤ D.load i x) :
    1 ≤ D.deficit i x := by
  have k := (D.value i wx).1
  unfold deficit;have := nn (D.vacant i x);omega

theorem overEmpty {x : V} (wx : D.W x) (i : C) (p : 2 ≤ D.load i x) :
    1 ≤ sum (fun j => I (D.vacant j x)) := by
  rw [D.vertexCost wx]
  exact Int.le_trans (D.overPay wx i p) (single (fun j => (D.prices j wx).1) i)

theorem emptyOver {x : V} (wx : D.W x) (i : C) (p : D.vacant i x) :
    D.repeats x := by
  have l : 1 ≤ sum (fun j => I (D.vacant j x)) := notEmpty (P:=fun j => D.vacant j x) p
  rw [D.vertexCost wx] at l
  apply Classical.byContradiction;intro bad
  have le : sum (fun j => D.deficit j x) ≤ sum (fun _ : C => (0:Int)) := by
    apply mono;intro j
    have a : D.load j x < 2 := by
      have : ¬ 2 ≤ D.load j x := fun h => bad ⟨j,h⟩
      omega
    have h := (D.prices j wx).2
    have n := (D.value j wx).2.1
    have z : D.load j x * (D.load j x-1) = 0 := by
      have : D.load j x = 0 ∨ D.load j x = 1 := by omega
      rcases this with e|e <;> simp [e]
    omega
  rw [const,Int.mul_zero] at le;omega

theorem cliqueVacancies {i j : C} (diff : j ≠ i) {B : V → Prop}
    (inside : ∀ x, B x → D.W x)
    (cl : ∀ x y, B x → B y → (D.G i).adj x y) :
    D.q * onS B (fun x => I (D.vacant j x)) ≤ D.holes j := by
  let k := fun x y => I (D.vacant j x) * I ((D.G j).adj x y)
  have left : onS B (fun x => onS D.W (k x)) =
      D.q * onS B (fun x => I (D.vacant j x)) := by
    rw [←onMul];apply onEq;intro x bx
    unfold k;rw [onMul]
    change I (D.vacant j x) * deg (D.G j) D.W x = _
    by_cases v : D.vacant j x
    · have e := v.1;unfold slot at e
      rw [pos v,Int.one_mul,Int.mul_one];omega
    · simp [neg v]
  rw [←left,onSwap]
  apply onMono;intro y wy
  unfold k
  simp only [←both,onI]
  by_cases vy : D.vacant j y
  · rw [pos vy];apply szLeOne;intro x z hx hz
    apply Classical.byContradiction;intro ne
    have link := (D.parts j).link x y z (inside x hx.1) wy (inside z hz.1)
      hx.2.2 ((D.G j).sym hz.2.2)
    exact diff (D.unique ne link (cl x z hx.1 hz.1))
  · rw [neg vy]
    apply Int.le_of_not_gt;intro more
    obtain ⟨x,bx,vx,xy⟩ := someP more
    exact vy ((D.sameBlock (inside x bx) wy xy).mp vx)

theorem bounds {i : C} {x : V} (wx : D.W x) (big : 2 ≤ D.load i x) :
    D.q*(D.q+1) ≤ sum D.holes ∧ 2*D.q ≤ size D.carriers := by
  let B := fun z => D.W z ∧ (D.G i).adj x z
  have inside (z) (h : B z) := h.1
  have cl (z u) (hz : B z) (hu : B u) : (D.G i).adj z u :=
    (D.parts i).link z x u hz.1 wx hu.1 ((D.G i).sym hz.2) hu.2
  have nB : size B = D.q := by
    have k := (D.value i wx).2.2 (by omega)
    unfold slot at k
    change size (fun z => D.W z ∧ (D.G i).adj x z) = D.q
    rw [← degSize];omega
  have many (z) (h : B z) : 2 ≤ D.load i z := by rw [←D.loadEq wx h.1 h.2];exact big
  have notVac (z) (h : B z) : ¬D.vacant i z := by
    intro hz;have := hz.2; have := many z h;omega
  have own : D.q ≤ D.holes i := by
    rw [D.vacancyCost]
    have l := onMono (P:=B) (f:=fun _ => 1) (g:=D.deficit i)
      (fun z h => D.overPay h.1 i (many z h))
    rw [onConst,nB,Int.mul_one] at l
    exact Int.le_trans l (thin inside (fun z h => (D.prices i h).1))
  constructor
  · have count : D.q ≤ sum (fun j => onS B (fun z => I (D.vacant j z))) := by
      have l := onMono (P:=B) (f:=fun _ => 1)
        (fun z h => D.overEmpty h.1 i (many z h))
      rw [onConst,nB,Int.mul_one,onSum] at l
      exact l
    have cost : sum (fun j => D.q * onS B (fun z => I (D.vacant j z)) +
        D.q * I (j=i)) ≤ sum D.holes := by
      apply mono;intro j
      by_cases e : j=i
      · subst j
        have z : onS B (fun v => I (D.vacant i v)) = onS B (fun _ => 0) :=
          onEq fun v h => neg (notVac v h)
        rw [z,onConst,Int.mul_zero,Int.mul_zero,Int.zero_add,pos (show i=i from rfl),Int.mul_one];exact own
      · rw [neg e,Int.mul_zero,Int.add_zero]
        exact D.cliqueVacancies e inside cl
    rw [add,mul,mul,sing,Int.mul_one] at cost
    have h := Int.mul_le_mul_of_nonneg_left count (show 0 ≤ D.q by have := D.hq;omega)
    rw [Int.mul_add,Int.mul_one];omega
  · have l : size B + D.holes i ≤ size D.carriers := by
      unfold holes;rw [onI];unfold size;rw [← add]
      apply mono;intro z
      by_cases hz : B z
      · have c : D.carriers z := ⟨hz.1,i,many z hz⟩
        rw [pos hz,neg (show ¬(D.W z ∧ D.vacant i z) from fun h => notVac z hz h.2),pos c];omega
      rw [neg hz,Int.zero_add]
      by_cases v : D.W z ∧ D.vacant i z
      · have c : D.carriers z := ⟨v.1,D.emptyOver v.1 i v.2⟩
        rw [pos v,pos c];omega
      rw [neg v];exact nn _
    omega

def twice := sum (fun i => onS D.T (D.extra i))
theorem repair {x : V} (wx : D.W x) (o : D.repeats x) :
    2*(D.q+1) ≤ D.twice ∧ 2*D.q ≤ size D.carriers := by
  obtain ⟨i,p⟩ := o
  obtain ⟨b,c⟩ := D.bounds wx p
  refine ⟨?_,c⟩
  have co := mono (D.bill)
  rw [mul,mul] at co
  change 2 * sum D.holes ≤ D.q * D.twice at co
  apply Classical.byContradiction;intro h
  have v := Int.mul_pos (show 0<D.q from D.hq)
    (show 0<2*(D.q+1)-D.twice by omega)
  have f : D.q*(2*(D.q+1)-D.twice) = 2*(D.q*(D.q+1))-D.q*D.twice := by grind
  omega

def strip (i : C) : Graph V where
  adj x y := x=y ∨ (D.G i).adj x y ∧ (D.W x ∨ D.W y)
  refl _ := .inl rfl
  sym := by
    intro x y h
    rcases h with e|⟨a,b⟩
    · exact .inl e.symm
    · exact .inr ⟨(D.G i).sym a,b.symm⟩

theorem outer (i : C) {x : V} (wx : D.W x) (y : V) :
    (D.strip i).adj x y ↔ (D.G i).adj x y := by
  constructor
  · intro h;rcases h with h|h
    · subst y;exact (D.G i).refl x
    · exact h.1
  · exact fun h => Or.inr ⟨h,.inl wx⟩

theorem gOf {i : C} {x y : V} (e : (D.strip i).adj x y) : (D.G i).adj x y := by
  rcases e with e|e
  · subst y;exact (D.G i).refl x
  · exact e.1

theorem reg (safe : ∀ x, D.W x → ¬D.repeats x) (i : C) (x : V) :
    deg (D.strip i) (allV V) x = D.q+1 := by
  rw [degCut _ (cover D.W)]
  have eqW : deg (D.strip i) D.W x = deg (D.G i) D.W x := by
    unfold deg;apply onEq;intro y hy
    rw [show (D.strip i).adj x y ↔ (D.G i).adj x y from
      ⟨D.gOf,fun h => Or.inr ⟨h,.inr hy⟩⟩]
  rw [eqW]
  by_cases wx : D.W x
  · have eqT : deg (D.strip i) D.T x = D.load i x := by
      unfold load deg;apply onEq;intro y _;rw [D.outer i wx]
    rw [show outside D.W = D.T from rfl,eqT]
    obtain ⟨v,n,p⟩ := D.value i wx
    have m : ¬ 2 ≤ D.load i x := fun h => safe x wx ⟨i,h⟩
    have e : ¬ (D.slot i x = 1 ∧ D.load i x = 0) := fun h => safe x wx (D.emptyOver wx i h)
    unfold slot at *
    omega
  · have eqT : deg (D.strip i) D.T x = 1 := by
      rw [degSize]
      have eqx : size (fun y => D.T y ∧ (D.strip i).adj x y) = size (fun y => y=x) := by
        apply szEq; intro y
        constructor
        · intro h
          rcases h.2 with a|a
          · exact a.symm
          · exact False.elim (h.1 (a.2.resolve_left wx))
        · intro h;subst y;exact ⟨wx,(D.strip i).refl _⟩
      exact eqx.trans (sing x)
    rw [D.contact i x wx,show outside D.W = D.T from rfl,eqT]

theorem transitive (safe : ∀ x, D.W x → ¬D.repeats x) (i : C) (x y z : V)
    (h : (D.strip i).adj x y) (k : (D.strip i).adj y z) : (D.strip i).adj x z := by
  by_cases xy : x=y
  · subst x;exact k
  by_cases yz : y=z
  · subst z;exact h
  by_cases xz : x=z
  · subst z;exact (D.strip i).refl _
  have u : D.W x ∨ D.W y := (Or.resolve_left h xy).2
  have v : D.W y ∨ D.W z := (Or.resolve_left k yz).2
  have g := D.gOf h
  have j := D.gOf k
  by_cases wy : D.W y
  · by_cases wx : D.W x
    · apply (D.outer i wx z).mpr
      by_cases wz : D.W z
      · exact (D.parts i).link _ _ _ wx wy wz g j
      · exact (D.linkY i z wz).link _ _ _ (.inl wx) (.inl wy) (.inr rfl) g j
    by_cases wz : D.W z
    · exact Or.inr ⟨(D.linkY i x wx).link _ _ _ (.inr rfl) (.inl wy) (.inl wz) g j,.inr wz⟩
    exfalso
    apply safe y wy
    refine ⟨i,?_⟩
    unfold load;rw [degSize]
    exact size2 ⟨wx,(D.G i).sym g⟩ ⟨wz,j⟩ xz
  · have wx := u.resolve_right wy
    have wz := v.resolve_left wy
    exact (D.outer i wx z).mpr ((D.linkY i y wy).link _ _ _ (.inl wx) (.inr rfl) (.inl wz) g j)

end System
end FixGraph
