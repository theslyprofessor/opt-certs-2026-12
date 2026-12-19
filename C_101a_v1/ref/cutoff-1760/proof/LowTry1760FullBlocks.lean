/- Derived from FullBlocks.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760PressureSkip
import LowTry1760ShortBlocked
import LowTry1760LongBlocked
import LowTry1760SlotAssign

noncomputable section
open Classical Private617
namespace FixGraph.Front.Extension
open Replacement Inversion
set_option maxHeartbeats 4500000
set_option maxRecDepth 64000

variable {V : Type} [Space V] {G : Graph V} {P L W Q X skip : V → Prop}
variable {n prev i : Nat} {u B j p : Rat} {k : V → Int}
variable {l : V → Rat} {A H : V → V → Prop} {v : Row}
variable {F : V → V → Rat}

theorem Pressure.blocks (a : Pressure G P L W A H n prev i B u v k l F)
    (hr : 1760 ≤ n) (frame : Frame G P (n:Int)) (jp : j=1 ∧ p=v.p1 ∨ j=2 ∧ p=v.p2)
    (cnt : (size X:Rat)=j)
    (block : Blocking G P (resting G L Q X) X skip (n:Rat)⁻¹ l) :
    CompleteBlocks G P L Q X W skip A n v j p l := by
  intro t x rt wx
  have pr := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (show 0 < n by omega)))
  have yn := Rat.mul_nonneg (Rat.intCast_nonneg.mpr (sz (offeredList G P skip t x))) pr
  have yw := block.width pr rt x
  rw [cnt] at yw
  have w : missed G (sole G P t) (n:Rat)⁻¹ x = (width G P t x:Rat)/(n:Rat) := by
    rw [Rat.div_def]
    rfl
  rw [w] at yw
  by_cases sh : (width G P t x:Rat)/(n:Rat) ≤ v.V
  · exact a.shortBlocked hr frame rt.1 wx jp sh yn yw
  · exact a.longBlocked hr frame rt.1 wx jp (by grind) yn yw

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Pressure.blocks
