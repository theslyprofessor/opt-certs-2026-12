/- Derived from ServedAtoms.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760ServeMass
import LowTry1760SlotMass

/-! The actual copies used by the greedy allocation provide the weights in
the list estimates. There is just one allocation for the prescribed set. -/
noncomputable section
open Classical
namespace FixGraph.Front.Extension
open Replacement Inversion
set_option maxHeartbeats 4200000
variable {V U : Type} [Space V] [Space U] {G : Graph V}
variable {P O W skip : V → Prop} {m d : V → Int} {f : V × U → V}
variable {ρ D : Rat}

def servedRatio (G : Graph V) (P O W : V → Prop) (f : V × U → V) (x : V) :=
  (size (fun u => usable G P O W f (x,u)):Rat) / (num U:Rat)

theorem atomCount (K : V → Prop) (F : V × U → Prop) :
    size (fun a : V × U => K a.1 ∧ F a) =
      onS K (fun x => size (fun u => F (x,u))) := by
  unfold size onS
  rw [sumPairs]
  apply eq
  intro x
  by_cases h : K x
  · simp [I,h]
  · simp [I,h,const]

omit [Space V] in
theorem atomShare (pn : 0 < num U) (G : Graph V) (P O W : V → Prop)
    (f : V × U → V) (x : V) :
    servedRatio G P O W f x * (num U:Rat) = (size (fun u => usable G P O W f (x,u)):Rat) := by
  have n := Rat.intCast_pos.mpr pn
  exact Rat.div_mul_cancel (by grind)

theorem atomMass (pn : 0 < num U) (G : Graph V) (P O W K : V → Prop) (f : V × U → V) :
    rows K (servedRatio G P O W f) * (num U:Rat) =
    (size (fun a => K a.1 ∧ usable G P O W f a):Rat) := by
  rw [←qRight,qEq (g:=fun x => (size (fun u => usable G P O W f (x,u)):Rat))
    (fun x _ => atomShare pn G P O W f x),qCast, atomCount]

theorem massOfSlots (pn : 0 < num U) (G : Graph V) (P O W X : V → Prop)
    (f : V × U → V) (H : V → V → Prop) (ρ α : Rat) (unit : (num U:Rat)*α=ρ) :
    available G X H (servedRatio G P O W f) ρ = slotMass G P O W X H f α := by
  funext i
  have a : allowedSet G X H i = safeList G X H i := by
    funext y
    apply propext
    exact ⟨fun h => ⟨h.1,fun z u e => h.2 z u (G.sym e)⟩,
           fun h => ⟨h.1,fun z u e => h.2 z u (G.sym e)⟩⟩
  unfold available slotMass choices
  rw [a,←unit,←Rat.mul_assoc,atomMass pn]

theorem lostAtoms (pn : 0 < num U) (G : Graph V) (P O W : V → Prop) (f : V × U → V) :
    rows W (fun x => 1-servedRatio G P O W f x) * (num U:Rat) =
      (size (rejected G P O W f):Rat) := by
  have eqn : size (fun a : V × U => W a.1) =
       size (fun a => W a.1 ∧ usable G P O W f a) + size (rejected G P O W f) := by
    apply cutSize
    intro a
    by_cases aw : Replacement.active G O W a.1
    · by_cases pf : P (f a) <;> simp [I,usable,rejected,aw,pf,aw.1]
    simp [I,usable,rejected,aw]
  rw [sizePairs] at eqn
  have eqr := congrArg (fun w : Int => (w:Rat)) eqn
  simp only [Rat.intCast_add, Rat.intCast_mul] at eqr
  rw [qSub,qConst,Rat.mul_one]
  have h := atomMass pn G P O W W f
  grind

theorem serveActual (service : OfferedService G P O W skip m d f)
    (sub : ∀ i, O i → P i) (pn : 0 < num U) {α : Rat} (unit : (num U:Rat)*α=ρ)
    (pos : 0 ≤ α) (limit : (onS O d:Rat)*α ≤ D) :
    Served W (servedRatio G P O W f) ρ D := by
  have pu := Rat.intCast_pos.mpr pn
  constructor
  · intro x _
    have eqn := atomShare pn G P O W f x
    have v := Rat.intCast_nonneg.mpr (sz (fun u => usable G P O W f (x,u)))
    have w := Rat.intCast_le_intCast.mpr (szNum (fun u => usable G P O W f (x,u)))
    exact ⟨Rat.le_of_mul_le_mul_right (by grind) pu,Rat.le_of_mul_le_mul_right (by grind) pu⟩
  have y := Rat.intCast_le_intCast.mpr (rejectedCount service sub)
  rw [←unit,←Rat.mul_assoc,lostAtoms pn]
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right y pos) limit

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.massOfSlots
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.serveActual
