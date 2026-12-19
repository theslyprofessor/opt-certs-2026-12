/- Derived from DiscountBridge.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760PaymentThreshold
import LowTry1760DiscountCore

/-! Connect an actual short demand to the discounted reserve bound. -/
noncomputable section
open Classical Private617 FixGraph.Front.Inversion FixGraph.Front.Replacement
namespace FixGraph.Front.Extension
set_option maxHeartbeats 4700000

variable {V : Type} [Space V] {G : Graph V} {P L W : V → Prop}
variable {r : Int} {ρ e l u : Rat} {v : Row} {i : V} {A : V → V → Prop} {k : V → Int}

def addedMass (A : V → V → Prop) (ρ : Rat) (i : V) := (size (A i):Rat)*ρ

theorem assignedCut {w z : Rat} (t : Removed G P L W A k w z)
    (li : L i) (y : V) :
    I (lightPart G P A i y) = I (sole G P i y) + I (A i y) :=
  unionCut (fun y p q => notSole (t.assigned i y li q).1 i p) y

theorem lightSize {w z : Rat} (t : Removed G P L W A k w z)
    (li : L i) (mass : (size (sole G P i):Rat)*ρ=1-u) :
    (size (lightPart G P A i):Rat)*ρ=1+(addedMass A ρ i-u) := by
  rw [cutSize (assignedCut t li),Rat.intCast_add]
  unfold addedMass
  grind

theorem assignmentUpper {w z : Rat} (t : Removed G P L W A k w z)
    (g : LightGuard v e) (pρ : 0 ≤ ρ)
    (slots : Places (r-size (sole G P i)) (k i) (1-v.w-v.p0))
    (li : L i) (defn : u=((r-size (sole G P i):Int):Rat)*ρ) (ua : u ≤ v.a) :
    addedMass A ρ i ≤ u*factorL v ∧ addedMass A ρ i ≤ v.a*factorL v ∧
    addedMass A ρ i-u ≤ extraL v := by
  have lim := Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr (t.limit i li)) pρ
  have hi := Rat.mul_le_mul_of_nonneg_right slots.fits pρ
  have le := Rat.mul_le_mul_of_nonneg_right lim (Rat.le_of_lt g.scale)
  have scale := congrArg (fun z => u*z) g.factor
  have cap : addedMass A ρ i ≤ u*factorL v := by
    unfold addedMass
    rw [←defn] at hi
    exact Rat.le_of_mul_le_mul_right (by grind) g.scale
  have y := g.above
  have a := Rat.mul_le_mul_of_nonneg_right ua (show 0 ≤ factorL v-1 by grind)
  unfold extraL
  grind

theorem discountWitness (g : LightGuard v e) (pρ : 0 < ρ)
    (unit : (r:Rat)*ρ=1) (t : Removed G P L W A k (v.w*(r:Rat)) (v.V*(r:Rat)))
    (li : L i) (label : Chosen G P W i v ρ e l) (discounted : l < v.l) :
    size (A i)=k i ∧ ∃ x : Rat, v.w ≤ x ∧ x ≤ v.V ∧
      (∀ y, A i y → missed G (sole G P i) ρ y ≤ x) ∧
      2*v.a*x+v.a*v.a-2*saved v e ≤ 2*v.Q*(l-e-v.Q/2) := by
  obtain ⟨x,h,small,slope⟩ := label.witness discounted
  have ux : (width G P i x:Rat) ≤ v.V*(r:Rat) := by
    have a := congrArg (fun q => v.V*q) unit
    change (width G P i x:Rat)*ρ ≤ v.V at small
    exact Rat.le_of_mul_le_mul_right (by grind) pρ
  obtain ⟨full,low⟩ := t.earlier i x li h.1 h.2 ux
  have wide := (Rat.mul_lt_mul_right pρ).mpr (t.wide i x li h.1 h.2)
  have q := congrArg (fun z => v.w*z) unit
  have a := label.low
  have start := g.alt.resolve_left (show lower v e ≠ v.l by grind)
  unfold sq at start
  refine ⟨full,missed G (sole G P i) ρ x,?_,small,?_,
    discountGuard (show 2*v.a*lower v e+v.a*v.a/2 < v.Q*(lower v e-v.Q/2-e)+saved v e
      by grind) slope⟩
  · change v.w ≤ (width G P i x:Rat)*ρ
    grind
  exact fun y p => Rat.mul_le_mul_of_nonneg_right
    (Rat.intCast_le_intCast.mpr (low y p)) (Rat.le_of_lt pρ)

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.assignmentUpper
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.discountWitness
