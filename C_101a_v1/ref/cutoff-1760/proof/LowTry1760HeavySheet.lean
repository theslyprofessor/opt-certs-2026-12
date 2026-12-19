/- Derived from HeavySheet.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760PartVolume
import RatRows

/-! Account for the common pool before choosing any representatives. -/
noncomputable section
open Classical
namespace FixGraph.Front.Extension
open Inversion Replacement
set_option maxHeartbeats 2700000
variable {V : Type} [Space V]
variable {T S W : V → Prop} {H : V → V → Prop} {ρ e U d η : Rat}

def drift (H : V → V → Prop) (ρ : Rat) (i : V) : Rat := (size (H i):Rat)*ρ-1
def unpaid (G : Graph V) (H : V → V → Prop) (ρ : Rat) (i : V) : Rat :=
  (debt G (H i):Rat)*ρ*ρ/2
def surplus (G : Graph V) (H : V → V → Prop) (ρ : Rat) (i : V) : Rat :=
  unpaid G H ρ i - (1-ρ)*drift H ρ i

theorem driftSum (s : IsSplit W T H) (ρ : Rat) :
    rows T (drift H ρ) = (size W:Rat)*ρ-(size T:Rat) := by
  unfold drift
  rw [qSub,qRight,qCast,s.total,qConst,Rat.mul_one]

theorem unpaidSum (G : Graph V) (H : V → V → Prop) (ρ : Rat) (T : V → Prop) :
    rows T (unpaid G H ρ) = (debtIn G T H:Rat)*ρ*ρ/2 := by
  have h : ∀ t : Rat, t/2 = t*(1/2) := fun t => by grind
  unfold unpaid debtIn
  rw [qEq (g:=fun i => (debt G (H i):Rat)*ρ*ρ*(1/2)) (fun i _ => h _),qRight,qRight,qRight,qCast,←h]

theorem partOfPool {f : V → Rat} (p : ∀ i, T i → 0 ≤ f i) (sub : ∀ i, S i → T i) :
    rows S f ≤ rows T f := by
  rw [qRestrict sub]
  apply qMono
  intro i ti
  by_cases a : S i
  · simp [pos a]
  · simpa [neg a] using p i ti

theorem pointPool {f : V → Rat} (p : ∀ i, T i → 0 ≤ f i) {i : V} (a : T i) :
    f i ≤ rows T f := by
  have u := partOfPool (S:=fun j => j=i) p (by intro j e; exact e.symm ▸ a)
  have q : rows (fun j => j=i) f = (size (fun j => j=i):Rat)*f i := by
    rw [←qConst]
    exact qEq fun j e => by rw [e]
  rw [q,show size (fun j => j=i) = 1 from sing i] at u
  simpa using u

structure Pool (T : V → Prop) (z μ R : V → Rat) (ρ U d : Rat) : Prop where
  debit : ∀ i, T i → 0 ≤ μ i
  credit : ∀ i, T i → 0 ≤ R i
  defn : ∀ i, T i → R i = μ i-(1-ρ)*z i
  cap : rows T μ ≤ U
  total : rows T z = d

variable {z μ R : V → Rat}

theorem Pool.aggregate (h : Pool T z μ R ρ U d) :
    rows T R ≤ U-(1-ρ)*d := by
  rw [qEq h.defn,qSub,qMul,h.total]
  have t := h.cap
  grind

theorem Pool.part (h : Pool T z μ R ρ U d) {i : V} (a : T i)
    (pr : 0 ≤ ρ) (hr : ρ ≤ e) (pe : e < 1) (nη : 0 ≤ η) (b : -η ≤ d) :
    R i ≤ U+η ∧ z i ≤ U/(1-e) := by
  have u := h.aggregate
  have x := pointPool h.credit a
  have t := Rat.mul_nonneg (show 0 ≤ 1-ρ by grind) (show 0 ≤ d+η by grind)
  have y := Rat.le_trans (pointPool h.debit a) h.cap
  have v := h.debit i a
  have l := h.credit i a
  have f := h.defn i a
  have he : 0 < 1-e := by grind
  have q : U/(1-e)*(1-e)=U := Rat.div_mul_cancel (by grind)
  constructor
  · have w := Rat.mul_nonneg pr nη
    grind
  · apply Rat.le_of_mul_le_mul_right _ he
    by_cases nn : 0 ≤ z i
    · have w := Rat.mul_nonneg nn (show 0 ≤ e-ρ by grind)
      grind
    · have w := Rat.mul_nonneg (Rat.le_of_lt he) (show 0 ≤ -z i by grind)
      grind

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Pool.part
