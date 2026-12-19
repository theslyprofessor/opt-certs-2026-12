import Turan
noncomputable section
open Classical
namespace FixGraph
set_option maxHeartbeats 1800000
variable {V C : Type} [Space V] [Space C]

def allV (V : Type) : V → Prop := fun _ => True
def outside (W : V → Prop) := fun x => ¬ W x

theorem allSize (V : Type) [Space V] : size (allV V) = num V := by
  simp [size,allV,I,const]
omit [Space V] in
theorem cover (W : V → Prop) (x : V) :
    I (allV V x) = I (W x) + I (outside W x) := by
  by_cases h : W x <;> simp [outside,allV,I,h]
omit [Space V] in
theorem plusOne {W : V → Prop} {v : V} (h : ¬W v) (x : V) :
    I (W x ∨ x=v) = I (W x) + I (x=v) := by
  by_cases he : x=v
  · subst x;simp [I,h]
  · simp [I,he]
theorem degAdd (G : Graph V) {W : V → Prop} {y : V} (h : ¬W y) (x : V) :
    deg G (fun z => W z ∨ z=y) x = deg G W x + I (G.adj x y) := by
  rw [degCut G (plusOne h)];unfold deg;rw [onOne]
theorem volAdd (G : Graph V) {W : V → Prop} {y : V} (h : ¬W y) :
    vol G (fun z => W z ∨ z=y) = vol G W + 2*deg G W y + 1 := by
  have s (x : V) : I (W x ∨ x=y) = I (x=y) + I (W x) := by
    rw [plusOne h,Int.add_comm]
  rw [volCut G s,onOne,onOne,degAdd _ h,pos (G.refl y)];omega

theorem restrictCap {G : Graph V} {r : Int} (capG : cap G (allV V) r)
    (W : V → Prop) : cap G W r :=
  fun P _ h => capG P (fun _ _ => trivial) h

/- W is the complement of the independent set of the core.
   All off-diagonal colored edges with both endpoints outside W are extra. -/
structure System (V C : Type) [Space V] [Space C] where
  W : V → Prop
  G : C → Graph V
  q : Int
  r : Int
  hq : 1 ≤ q
  hr : 1 ≤ r
  order : num V = (q+1)*r
  valid : ∀ i, cap (G i) (allV V) r
  unique : ∀ {i j x y}, x ≠ y → (G i).adj x y → (G j).adj x y → i=j
  regW : ∀ x, W x → sum (fun i => deg (G i) (allV V) x) = num C * (q+1)
  regT : ∀ y, ¬W y → sum (fun i => deg (G i) W y) = num C * q

namespace System
variable (D : System V C)
def T := outside D.W
theorem cutOrder : size D.W + size D.T = (D.q+1)*D.r :=
  (cutSize (cover D.W)).symm.trans ((allSize _).trans D.order)

theorem spare (x : V) (wx : D.W x) :
    sum (fun i => deg (D.G i) D.T x) =
    sum (fun i => D.q+1-deg (D.G i) D.W x) := by
  have reg:=D.regW x wx
  have k : sum (fun i => deg (D.G i) (allV V) x) =
      sum (fun i => deg (D.G i) D.W x + deg (D.G i) D.T x) :=
    eq (fun i => degCut _ (cover D.W) x)
  rw [reg,add] at k
  rw [sub,const];omega

theorem budget :
    sum (fun i => vol (D.G i) D.W) = num C * bd D.q D.r (size D.W) := by
  have e : onS D.W (fun x => sum (fun i => deg (D.G i) D.T x)) =
      onS D.W (fun x => sum (fun i => D.q+1-deg (D.G i) D.W x)) :=
    onEq (fun x w => D.spare x w)
  rw [onSum,onSum] at e
  have a : sum (fun i => onS D.W (deg (D.G i) D.T)) = size D.T * (num C * D.q) := by
    have sw : sum (fun i => onS D.W (deg (D.G i) D.T)) =
        sum (fun i => onS D.T (deg (D.G i) D.W)) := eq (fun i => cross _ _ _)
    rw [sw,←onSum,←onConst]
    exact onEq D.regT
  change sum (fun i => onS D.W (deg (D.G i) D.T)) = _ at e
  simp only [onSub,onConst,sub,const] at e
  rw [a] at e
  unfold vol bd
  have l:=D.cutOrder
  have f := congrArg (fun z => z*(num C * D.q)) l
  grind

theorem tight (i : C) : vol (D.G i) D.W = bd D.q D.r (size D.W) := by
  have lower (j : C) := (turan (D.G j) D.W D.q D.r D.hq
    (Int.le_trans (by decide) D.hr) (restrictCap (D.valid j) D.W)).1
  have b := D.budget
  rw [←const] at b
  exact (sat (f:=fun _ : C => bd D.q D.r (size D.W)) lower (Int.le_of_eq b) i).symm

theorem parts (i : C) : Parts (D.G i) D.W D.q :=
  (turan _ _ _ _ D.hq (Int.le_trans (by decide) D.hr) (restrictCap (D.valid i) _)).2
    (Int.le_of_eq (D.tight i))

theorem insertBound {W : V → Prop} {y : V} (i : C)
    (tightW : vol (D.G i) W = bd D.q D.r (size W)) (h : ¬W y) :
    D.q ≤ deg (D.G i) W y ∧ (deg (D.G i) W y = D.q →
      vol (D.G i) (fun z => W z ∨ z=y) = bd D.q D.r (size (fun z => W z ∨ z=y))) := by
  have lb := (turan (D.G i) (fun z => W z ∨ z=y) _ _ D.hq
    (Int.le_trans (by decide) D.hr) (restrictCap (D.valid i) _)).1
  rw [volAdd _ h,tightW,addPoint W y h] at lb ⊢
  unfold bd at *
  rw [Int.mul_add _ (size W) 1,Int.mul_one] at lb ⊢
  omega

theorem contact (i : C) (y : V) (ty : D.T y) : deg (D.G i) D.W y = D.q := by
  have low (j : C) := (D.insertBound j (D.tight j) ty).1
  have b := D.regT y ty
  rw [←const] at b
  exact (sat (f:=fun _ : C => D.q) low (Int.le_of_eq b) i).symm

theorem added (i : C) (y : V) (ty : D.T y) :
    vol (D.G i) (fun z => D.W z ∨ z=y) = bd D.q D.r (size (fun z => D.W z ∨ z=y)) :=
  (D.insertBound i (D.tight i) ty).2 (D.contact i y ty)

theorem linkY (i : C) (y : V) (ty : D.T y) :
    Parts (D.G i) (fun z => D.W z ∨ z=y) D.q :=
  (turan _ _ _ _ D.hq (Int.le_trans (by decide) D.hr) (restrictCap (D.valid i) _)).2
    (Int.le_of_eq (D.added i y ty))

theorem forced {i : C} {x y z : V} (wx : D.W x) (ty : D.T y) (tz : D.T z)
    (hy : (D.G i).adj x y) (hz : (D.G i).adj x z) : (D.G i).adj y z := by
  apply Classical.byContradiction;intro no
  have ny : ¬(D.W z ∨ z=y) := by
    intro h;rcases h with w|e
    · exact tz w
    · subst z;exact no ((D.G i).refl y)
  have zdeg : deg (D.G i) (fun v => D.W v ∨ v=y) z = D.q := by
    rw [degAdd _ (show ¬D.W y from ty),D.contact i z tz,
        neg (show ¬(D.G i).adj z y from fun k => no ((D.G i).sym k)),Int.add_zero]
  have l := (D.insertBound i (D.added i y ty) ny).2 zdeg
  have a := (turan _ _ _ _ D.hq (Int.le_trans (by decide) D.hr)
    (restrictCap (D.valid i) _)).2 (Int.le_of_eq l)
  exact no (a.link y x z (.inl (.inr rfl)) (.inl (.inl wx)) (.inr rfl) ((D.G i).sym hy) hz)

def load (i : C) (x : V) := deg (D.G i) D.T x
def slot (i : C) (x : V) := D.q+1-deg (D.G i) D.W x

theorem hasSlot {i : C} {x y : V} (wx : D.W x) (ty : D.T y)
    (e : (D.G i).adj x y) : D.slot i x = 1 := by
  have f := (D.linkY i y ty).val x (.inl wx)
  rw [degAdd _ (show ¬D.W y from ty),pos e] at f
  have := (D.parts i).val x wx
  unfold slot;omega

theorem slotEq {i : C} {x z : V} (wx : D.W x) (wz : D.W z) (e : (D.G i).adj x z) :
    D.slot i x = D.slot i z := by
  unfold slot deg
  have k : ∀ u, D.W u → I ((D.G i).adj x u) = I ((D.G i).adj z u) := by
    intro u hu
    have h := (D.parts i).link
    rw [show (D.G i).adj x u ↔ (D.G i).adj z u from
      ⟨h z x u wz wx hu ((D.G i).sym e), h x z u wx wz hu e⟩]
  rw [onEq k]

theorem loadEq {i : C} {x z : V} (wx : D.W x) (wz : D.W z) (e : (D.G i).adj x z) :
    D.load i x = D.load i z := by
  unfold load deg
  apply onEq;intro u hu
  have h := (D.linkY i u hu).link
  rw [show (D.G i).adj x u ↔ (D.G i).adj z u from
    ⟨h z x u (.inl wz) (.inl wx) (.inr rfl) ((D.G i).sym e),
     h x z u (.inl wx) (.inl wz) (.inr rfl) e⟩]

end System
end FixGraph
