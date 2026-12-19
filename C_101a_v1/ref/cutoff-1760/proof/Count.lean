import Support
noncomputable section
open Classical
namespace FixGraph
set_option maxHeartbeats 2000000
variable {V C : Type} [Space V] [Space C]

theorem partitionSize {P Q : V → Prop} (incl : ∀ x, P x → Q x) :
    onS Q (fun x => I (P x)) = size P := by
  rw [onI];apply szEq;intro x;exact ⟨And.right,fun h => ⟨incl x h,h⟩⟩

theorem notEmpty {P : V → Prop} {x : V} (h : P x) : 1 ≤ size P := by
  have l : size (fun z => z=x) ≤ size P :=
    sizeMono fun z hz => (show z=x from hz).symm ▸ h
  rw [show size (fun z => z=x)=1 from sing x] at l;exact l

theorem degTwo {G : Graph V} {T : V → Prop} {x : V} (h : 2 ≤ deg G T x) :
    ∃ y z, T y ∧ T z ∧ y ≠ z ∧ G.adj x y ∧ G.adj x z := by
  apply Classical.byContradiction;intro bad
  rw [degSize] at h
  have m : size (fun y => T y ∧ G.adj x y) ≤ 1 := by
    apply szLeOne;intro y z hy hz
    exact Classical.byContradiction fun ne => bad ⟨y,z,hy.1,hz.1,ne,hy.2,hz.2⟩
  omega

theorem dotSwap (G : Graph V) (A B : V → Prop) (f : V → Int) :
    onS A (fun x => onS B (fun y => I (G.adj x y)*f y)) =
    onS B (fun y => deg G A y * f y) := by
  rw [onSwap];apply onEq;intro y _
  unfold deg onS
  rw [← mulR];apply eq;intro x
  dsimp only
  rw [show G.adj x y ↔ G.adj y x from ⟨G.sym,G.sym⟩,Int.mul_assoc]

namespace System
variable (D : System V C)

def vacant (i : C) (x : V) := D.slot i x = 1 ∧ D.load i x = 0
def deficit (i : C) (x : V) := I (D.vacant i x) + D.load i x - D.slot i x
def extra (i : C) (y : V) := deg (D.G i) D.T y - 1
def holes (i : C) := onS D.W (fun x => I (D.vacant i x))

theorem value (i : C) {x : V} (wx : D.W x) :
    (D.slot i x = 0 ∨ D.slot i x = 1) ∧ 0 ≤ D.load i x ∧
    (0 < D.load i x → D.slot i x = 1) := by
  have k := (D.parts i).val x wx
  refine ⟨by unfold slot;omega,dn _ _ _,?_⟩
  intro p
  unfold load at p
  rw [degSize] at p
  obtain ⟨y,t,h⟩ := someP p
  exact D.hasSlot wx t h

theorem prices (i : C) {x : V} (wx : D.W x) :
    0 ≤ D.deficit i x ∧ 2*D.deficit i x ≤ D.load i x*(D.load i x-1) := by
  obtain ⟨v,nn0,p⟩ := D.value i wx
  unfold deficit vacant
  by_cases z : D.load i x = 0
  · rcases v with v|v <;> simp [I,z,v]
  have e := p (by omega)
  rw [neg (show ¬(D.slot i x = 1 ∧ D.load i x = 0) from fun h => z h.2),e]
  have hb : 0 ≤ (D.load i x-2)*(D.load i x-1) := by
    by_cases h : D.load i x = 1
    · simp [h]
    · exact Int.mul_nonneg (by omega) (by omega)
  rw [Int.sub_mul] at hb
  omega

theorem totals (i : C) :
    onS D.W (D.load i) = onS D.W (D.slot i) := by
  unfold load slot
  rw [cross, onSub, onConst, onEq (P:=D.T) (f:=deg (D.G i) D.W) (g:=fun _ => D.q)
    (D.contact i), onConst]
  change size D.T * D.q = size D.W * (D.q+1) - vol (D.G i) D.W
  rw [D.tight];unfold bd
  have h := congrArg (fun z => z * D.q) D.cutOrder
  grind

theorem vacancyCost (i : C) :
    D.holes i = onS D.W (D.deficit i) := by
  unfold holes deficit;rw [onSub,onAdd,D.totals];omega

theorem vertexCost {x : V} (wx : D.W x) :
    sum (fun i => I (D.vacant i x)) = sum (fun i => D.deficit i x) := by
  have h : sum (fun i => D.load i x) = sum (fun i => D.slot i x) := D.spare x wx
  unfold deficit;rw [sub,add,h];omega

theorem sameBlock {i : C} {x z : V} (wx : D.W x) (wz : D.W z) (e : (D.G i).adj x z) :
    D.vacant i x ↔ D.vacant i z := by
  unfold vacant;rw [D.slotEq wx wz e,D.loadEq wx wz e]

theorem localBill (i : C) {x : V} (wx : D.W x) :
    2 * D.deficit i x ≤ onS D.T (fun y => I ((D.G i).adj x y) * D.extra i y) := by
  refine Int.le_trans (D.prices i wx).2 ?_
  have e : D.load i x * (D.load i x-1) =
      onS D.T (fun y => I ((D.G i).adj x y) * (D.load i x-1)) := by
    unfold onS
    simp only [← Int.mul_assoc,mulR]
    rfl
  rw [e]
  apply onMono;intro y ty
  by_cases hy : (D.G i).adj x y
  · rw [pos hy,Int.one_mul,Int.one_mul]
    have cmp : D.load i x ≤ deg (D.G i) D.T y := by
      unfold load;rw [degSize,degSize]
      exact sizeMono (fun z h => ⟨h.1,D.forced wx ty h.1 hy h.2⟩)
    unfold extra;omega
  · simp [neg hy]

theorem bill (i : C) : 2*D.holes i ≤ D.q * onS D.T (D.extra i) := by
  rw [D.vacancyCost,← onMul,← onMul]
  have m := onMono (P:=D.W) (fun x wx => D.localBill i wx)
  rw [dotSwap] at m
  apply Int.le_trans m
  apply onMono;intro y ty;rw [D.contact i y ty];omega

end System
end FixGraph
