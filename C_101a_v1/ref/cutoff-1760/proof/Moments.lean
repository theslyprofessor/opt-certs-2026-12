import Repair
noncomputable section
open Classical
namespace FixGraph
set_option maxHeartbeats 1800000
variable {V C : Type} [Space V] [Space C]

theorem rightMul (P : V → Prop) (f : V → Int) (c : Int) :
    onS P (fun x => f x*c) = onS P f * c := by
  unfold onS; simp only [← Int.mul_assoc,mulR]

theorem square (x : Int) : 0 ≤ x*x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have a := Int.mul_nonneg (show 0 ≤ -x by omega) (show 0 ≤ -x by omega)
    rw [Int.neg_mul,Int.mul_neg,Int.neg_neg] at a;exact a

theorem cs (P : V → Prop) (f : V → Int) :
    onS P f * onS P f ≤ size P * onS P (fun x => f x * f x) := by
  have h (x : V) :
      (2*f x)*onS P f ≤ size P*(f x*f x) + onS P (fun y => f y*f y) := by
    rw [←onMul,←onConst,←onAdd]
    apply onMono;intro y _
    have := square (f x-f y)
    grind
  have l := onMono (P:=P) (fun x _ => h x)
  rw [rightMul,onMul,onAdd,onMul,onConst] at l
  rw [Int.mul_assoc] at l
  omega

namespace System
variable (D : System V C)
def h (x : V) := sum (fun i => I (D.vacant i x))
def crossCost (i j : C) (x : V) := D.deficit i x * I (D.vacant j x)
def z := sum D.holes
def energy := sum (fun i => D.holes i*D.holes i)

theorem uniform {i : C} {x y : V} (wx : D.W x) (wy : D.W y) (e : (D.G i).adj x y) :
    D.deficit i x = D.deficit i y := by
  unfold deficit
  rw [D.sameBlock wx wy e,D.loadEq wx wy e,D.slotEq wx wy e]

theorem diagCost (i : C) (x : V) : D.crossCost i i x = 0 := by
  unfold crossCost
  by_cases v : D.vacant i x
  · unfold deficit;rw [pos v,v.1,v.2];decide
  · simp [neg v]

theorem productCost {i j : C} (ne : j ≠ i) :
    D.q*(D.q * onS D.W (D.crossCost i j)) ≤ D.holes j * D.holes i := by
  let k := fun x y => I ((D.G i).adj x y) * D.crossCost i j y
  have inner (x : V) (wx : D.W x) :
      D.q * onS D.W (k x) ≤ D.holes j * D.deficit i x := by
    let B := fun z => D.W z ∧ (D.G i).adj x z
    have cl (z u) (hz : B z) (hu : B u) : (D.G i).adj z u :=
      (D.parts i).link z x u hz.1 wx hu.1 ((D.G i).sym hz.2) hu.2
    have b := D.cliqueVacancies ne (B:=B) (fun y t => t.1) cl
    have e : onS D.W (k x) = onS B (fun y => I (D.vacant j y))*D.deficit i x := by
      rw [←rightMul];unfold onS
      apply eq;intro y;unfold k B crossCost;rw [both]
      by_cases a : (D.G i).adj x y
      · by_cases u : D.W y
        · rw [D.uniform wx u a];grind
        · simp [neg u]
      · simp [neg a]
    rw [e,←Int.mul_assoc]
    exact Int.mul_le_mul_of_nonneg_right b (D.prices i wx).1
  have l := onMono inner
  rw [onMul,onMul] at l
  have f : onS D.W (fun x => onS D.W (k x)) = D.q * onS D.W (D.crossCost i j) := by
    unfold k;rw [dotSwap,←onMul];apply onEq;intro x wx
    by_cases s : D.slot i x = 1
    · unfold slot at s
      rw [show deg (D.G i) D.W x = D.q by omega]
    · obtain ⟨v,t,p⟩ := D.value i wx
      have no : D.load i x=0 := by
        apply Classical.byContradiction;intro b
        exact s (p (by omega))
      have nv : ¬D.vacant i x := fun h => s h.1
      simp [crossCost,deficit,no,neg nv,show D.slot i x=0 by omega]
  rw [f,←D.vacancyCost] at l
  exact l

theorem pairCost (i j : C) :
    D.q*(D.q * onS D.W (D.crossCost i j)) + I (j=i)*(D.holes i*D.holes i)
    ≤ D.holes j * D.holes i := by
  by_cases e : j=i
  · subst j; simp [I,show D.crossCost i i = fun _ => 0 from funext (D.diagCost i),onConst]
  rw [neg e,Int.zero_mul,Int.add_zero]
  exact D.productCost e

theorem mass : onS D.W D.h = D.z := by
  unfold h;rw [onSum];rfl

theorem h2 :
    D.q * (D.q * onS D.W (fun x => D.h x * D.h x)) + D.energy ≤ D.z * D.z := by
  have costs (i : C) :
      D.q * (D.q * onS D.W (fun x => D.deficit i x * D.h x)) +
        D.holes i*D.holes i ≤ D.z * D.holes i := by
    have v := mono (D.pairCost i)
    rw [add,mul,mul,mulR,sing,Int.one_mul,mulR] at v
    have e : sum (fun j => onS D.W (D.crossCost i j)) =
        onS D.W (fun x => D.deficit i x * D.h x) := by
      unfold crossCost h
      rw [←onSum];simp only [mul]
    rw [e] at v;exact v
  have l := mono costs
  rw [add,mul,mul,mul] at l
  have e : sum (fun i => onS D.W (fun x => D.deficit i x * D.h x)) =
      onS D.W (fun x => D.h x * D.h x) := by
    rw [←onSum];apply onEq;intro x wx
    rw [mulR,←D.vertexCost wx];rfl
  rw [e] at l;exact l

theorem supported (f : Int → Int) (zeroF : f 0 = 0) :
    onS D.carriers (fun x => f (D.h x)) = onS D.W (fun x => f (D.h x)) := by
  unfold onS;apply eq;intro x
  by_cases w : D.W x
  · by_cases m : D.repeats x
    · rw [pos (show D.carriers x from ⟨w,m⟩),pos w]
    have no (i : C) : ¬D.vacant i x := fun a => m (D.emptyOver w i a)
    have h0 : D.h x=0 := by simp [h,I,no,const]
    simp [h0,zeroF]
  have e : ¬D.carriers x := fun a => w a.1
  simp [neg e,neg w]

theorem carrierCS :
    D.z*D.z ≤ size D.carriers * onS D.W (fun x => D.h x*D.h x) := by
  have l := cs D.carriers D.h
  have a : onS D.carriers D.h = onS D.W D.h := D.supported (fun x => x) rfl
  rw [a,D.mass,D.supported (fun x => x*x) (by decide)] at l
  exact l

theorem colorCS : D.z*D.z ≤ num C * D.energy := by
  have e (f : C → Int) : onS (allV C) f = sum f := by
    unfold onS;apply eq;intro x;rw [pos (show allV C x from trivial),Int.one_mul]
  have l := cs (allV C) D.holes
  rw [allSize,e,e] at l;exact l

theorem gap : D.q*D.z ≤ D.energy := by
  unfold z energy;rw [←mul];apply mono;intro i
  have non : 0 ≤ D.holes i := by unfold holes;rw [onI];exact sz _
  by_cases e : D.holes i = 0
  · simp [e]
  apply Int.mul_le_mul_of_nonneg_right _ non
  unfold holes at *;rw [onI] at *
  obtain ⟨x,wx,vx⟩ := someP (show 0 < size (fun v => D.W v ∧ D.vacant i v) by omega)
  have a := vx.1;unfold slot at a
  have k : deg (D.G i) D.W x = D.q := by omega
  rw [degSize] at k;rw [←k]
  apply sizeMono;intro y yb
  exact ⟨yb.1,(D.sameBlock wx yb.1 yb.2).mp vx⟩

end System
end FixGraph
