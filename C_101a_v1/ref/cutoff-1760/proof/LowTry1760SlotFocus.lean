/- Derived from SlotFocus.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760SlotColumns
import LowTry1760TouchFlow
noncomputable section
open Classical
namespace FixGraph.Front.Replacement
open FixGraph.Front.Inversion
set_option maxHeartbeats 5100000
set_option maxRecDepth 60000

variable {V U : Type} [Space V] [Space U] {G : Graph V}
variable {P Q A L H O T W skip : V → Prop} {B : V → V → Prop}
variable {m d : V → Int} {f : V × U → V} {r : Int}

variable {R ρ : Rat}

theorem slotRawNN {i : V} (pr : 0 ≤ ρ) (h : 0 < slotMass G P O W A B f ρ i) (x : V) :
    0 ≤ rawFlow (slotMass G P O W A B f ρ) (slotFlow G P O W A B f) i x := by
  rw [slotFlowEq pr h]
  exact Rat.mul_nonneg (Rat.intCast_nonneg.mpr (sz _)) pr

theorem Slots.focus (s : Slots G P O W skip T B m d f)
    (pr : 0 ≤ ρ) (unit : (num U:Rat)*ρ=R)
    {i : V} (ti : T i) (ready : 0 < slotMass G P O W A B f ρ i)
    (away : ∀ v, B i v → ¬W v) :
    concentrated P B R i
      (rawFlow (slotMass G P O W A B f ρ) (slotFlow G P O W A B f) i) := by
  intro l x pl b
  rw [slotFlowEq pr ready,←unit,←Rat.mul_assoc]
  apply Rat.mul_le_mul_of_nonneg_right _ pr
  rw [←Rat.intCast_mul]
  apply Rat.intCast_le_intCast.mpr
  by_cases e : l=i
  · subst l
    have hi : ¬O i := fun u => s.idle i u ti
    exact s.directCount pl b hi ti A
  · have z (a : V × U) : ¬supplies G P O W A B f i x a := by
      intro u
      have g := (s.occurs pl b ti u).resolve_left (fun w => e w.1)
      exact away a.1 u.1.1.1 g.2.1.1
    unfold size
    rw [eq (fun a => neg (z a)),const,Int.mul_zero,neg e,Int.zero_mul]
    exact Int.le_refl _

end FixGraph.Front.Replacement
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.slotRawNN
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.Slots.focus
