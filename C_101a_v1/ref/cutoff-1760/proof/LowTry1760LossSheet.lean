/- Derived from LossSheet.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760HeavySheet

/-! A single debit shared over all heavy lists, even when only some are required. -/
noncomputable section
open Classical
namespace FixGraph.Front.Extension
open Inversion Replacement
set_option maxHeartbeats 3800000
variable {V : Type} [Space V]
variable {T S : V → Prop} {ρ U d η a D : Rat} {z μ R : V → Rat}

def erode (z R : V → Rat) (a : Rat) (i : V) := z i+2*(R i/a)

theorem Pool.driftLow (h : Pool T z μ R ρ U d) (pa : 0 < a) (cut : a ≤ 1-ρ)
    {i : V} (p : T i) : 0 ≤ z i+R i/a := by
  have u : R i/a*a = R i := Rat.div_mul_cancel (by grind)
  have t := h.defn i p
  have s := h.debit i p
  have r := h.credit i p
  apply Rat.le_of_mul_le_mul_right _ pa
  by_cases l : 0 ≤ z i
  · have v := Rat.mul_nonneg l (Rat.le_of_lt pa)
    grind
  have v := Rat.mul_nonneg (show 0 ≤ -z i by grind) (show 0 ≤ 1-ρ-a by grind)
  grind

theorem Pool.erodeNN (h : Pool T z μ R ρ U d) (pa : 0 < a) (cut : a ≤ 1-ρ)
    {i : V} (p : T i) : 0 ≤ erode z R a i := by
  have u : R i/a*a = R i := Rat.div_mul_cancel (by grind)
  have r := h.credit i p
  have l := h.driftLow pa cut p
  have w : 0 ≤ R i/a := Rat.le_of_mul_le_mul_right (by grind) pa
  unfold erode
  grind

theorem Pool.erodeAll (h : Pool T z μ R ρ U d) (pa : 0 < a) :
    rows T (erode z R a) * a ≤ d*a+2*(U-(1-ρ)*d) := by
  have symm (i : V) (_ : T i) : R i/a*a = R i := Rat.div_mul_cancel (by grind)
  have e := qEq symm
  rw [qRight] at e
  unfold erode
  rw [qAdd,qMul,h.total]
  have u := h.aggregate
  grind

theorem Pool.lossAll (h : Pool T z μ R ρ U d) (pa : 0 < a) (cut : a ≤ 1-ρ)
    (pr : 0 ≤ ρ) (hn : 0 ≤ η) (b : -η ≤ d)
    (sub : ∀ i, S i → T i) (f : V → Rat) (bound : rows S f ≤ D+d) :
    rows S (fun i => erode z R a i + f i) ≤ 2*((U+η)/a)-2*η+D := by
  have l := h.erodeAll pa
  have t := partOfPool (fun _ p => h.erodeNN pa cut p) sub
  have q := Rat.mul_le_mul_of_nonneg_right t (Rat.le_of_lt pa)
  have m := Rat.mul_le_mul_of_nonneg_right bound (Rat.le_of_lt pa)
  have v := Rat.mul_nonneg (show 0 ≤ 1-ρ-a by grind) (show 0 ≤ η+d by grind)
  have r := Rat.mul_nonneg hn pr
  have u : (U+η)/a*a=U+η := Rat.div_mul_cancel (by grind)
  rw [qAdd]
  apply Rat.le_of_mul_le_mul_right _ pa
  grind

theorem Pool.oneAll (h : Pool T z μ R ρ U d) (pa : 0 < a) (cut : a ≤ 1-ρ)
    (pr : 0 ≤ ρ) (hn : 0 ≤ η) (b : -η ≤ d)
    (sub : ∀ i, S i → T i) (f : V → Rat) (bound : rows S f ≤ D+d) :
    rows S (fun i => R i/a + f i) ≤ (U+η)/a-η+D := by
  have u := h.aggregate
  have t := partOfPool h.credit sub
  have m := Rat.mul_le_mul_of_nonneg_right bound (Rat.le_of_lt pa)
  have v := Rat.mul_nonneg (show 0 ≤ 1-ρ-a by grind) (show 0 ≤ η+d by grind)
  have r := Rat.mul_nonneg hn pr
  have w : (U+η)/a*a=U+η := Rat.div_mul_cancel (by grind)
  have eq : rows S (fun i => R i/a)*a = rows S R := by
    rw [←qRight]
    exact qEq fun i _ => Rat.div_mul_cancel (by grind)
  rw [qAdd]
  apply Rat.le_of_mul_le_mul_right _ pa
  grind

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Pool.lossAll
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Pool.oneAll
