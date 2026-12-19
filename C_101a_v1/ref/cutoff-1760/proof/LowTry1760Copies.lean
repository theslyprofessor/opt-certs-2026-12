/- Derived from Copies.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760Portions
import LowTry1760PrefixService
import LowTry1760CapBasics
noncomputable section
open Classical Private617
namespace FixGraph.Front.Replacement
set_option maxHeartbeats 3600000
set_option maxRecDepth 60000

variable {V U : Type} [Space V] [Space U]
variable {A : V × U → Prop} {W : V → Prop}

def wt (A : V × U → Prop) (x : V) := size (fun a => A (x,a))

omit [Space V] in
theorem wtOutside (inside : ∀ z, A z → W z.1) {x : V} (notW : ¬W x) : wt A x = 0 := by
  have h (a : U) : ¬A (x,a) := fun az => notW (inside _ az)
  unfold wt size
  rw [eq (fun a => neg (h a)),const,Int.mul_zero]

theorem byFiberW (inside : ∀ z, A z → W z.1) (f : V → Int) :
    onS A (fun z => f z.1) = onS W (fun x => wt A x*f x) := by
  unfold onS
  rw [sumPairs]
  apply eq
  intro x
  change sum (fun a => I (A (x,a))*f x) = _
  rw [mulR]
  change wt A x * f x = I (W x)*(wt A x*f x)
  by_cases h : W x
  · rw [pos h,Int.one_mul]
  · rw [neg h,wtOutside inside h,Int.zero_mul,Int.zero_mul]

theorem sizeFiber (inside : ∀ z, A z → W z.1) :
    size A = onS W (wt A) := by
  simpa only [onConst,Int.mul_one] using byFiberW inside (fun _ => 1)

theorem debtFiber (inside : ∀ z, A z → W z.1) (G : Graph V) :
    debt (pull G Prod.fst) A =
    onS W (fun x => wt A x * onS W (fun y => wt A y*I (¬G.adj x y))) := by
  have h (z : V × U) : size (misses (pull G Prod.fst) A z) =
      onS W (fun y => wt A y*I (¬G.adj z.1 y)) := by
    rw [←byFiberW inside (fun y => I (¬G.adj z.1 y))]
    exact (onI A (fun t => ¬G.adj z.1 t.1)).symm
  rw [debtSum,←byFiberW inside (fun x => onS W (fun y => wt A y*I (¬G.adj x y)))]
  exact onEq (fun z _ => h z)

omit [Space V] in
theorem partLaw (n : 0 < num U) (A : V × U → Prop) :
    ∃ s : V → Rat, (∀ x, (num U:Rat)*s x=(wt A x:Rat)) ∧
      ∀ x, 0 ≤ s x ∧ s x ≤ 1 := by
  have p := Rat.intCast_pos.mpr n
  let s := fun x => (wt A x:Rat)/(num U:Rat)
  have eqn (x : V) : s x*(num U:Rat)=(wt A x:Rat) := Rat.div_mul_cancel (by grind)
  refine ⟨s,fun x => by rw [Rat.mul_comm,eqn],?_⟩
  intro x
  constructor
  · apply canR p
    rw [eqn,Rat.zero_mul]
    exact Rat.intCast_nonneg.mpr (sz _)
  · apply canR p
    rw [eqn,Rat.one_mul]
    exact Rat.intCast_le_intCast.mpr (szNum _)

theorem scaleSize (inside : ∀ z, A z → W z.1) {s : V → Rat}
    (hw : ∀ x, (num U:Rat)*s x=(wt A x:Rat)) :
    (num U:Rat)*rows W s=(size A:Rat) := by
  rw [sizeFiber inside,←qCast,←qMul]
  exact qEq (fun x _ => hw x)

theorem scaleDebt (inside : ∀ z, A z → W z.1) {s : V → Rat}
    (hw : ∀ x, (num U:Rat)*s x=(wt A x:Rat)) (G : Graph V) :
    (num U:Rat)*((num U:Rat)*pDebt G W s)=(debt (pull G Prod.fst) A:Rat) := by
  rw [debtFiber inside,←qCast,pDebt,←qMul,←qMul]
  apply qEq
  intro x _
  rw [Rat.intCast_mul,←qCast,←qMul,←qMul,←qMul]
  apply qEq
  intro y _
  rw [Rat.intCast_mul,←hw x,←hw y]
  grind

end FixGraph.Front.Replacement
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.scaleDebt
