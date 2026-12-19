/- Derived from SlotBridge.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760SlotLabels
import LowTry1760ServedAtoms
noncomputable section
open Classical
namespace FixGraph.Front.Extension
open Replacement Inversion
set_option maxHeartbeats 5200000
set_option maxRecDepth 65000

variable {V U : Type} [Space V] [Space U] {G : Graph V}
variable {P Q X L W skip : V → Prop} {H : V → V → Prop}
variable {m d : V → Int} {f : V × U → V} {r : Int}
variable {ρ α δ y : Rat}

variable {i : V} {O : V → Prop}

theorem mixedRequired (main : required P L Q i) (G : Graph V) (O W X : V → Prop)
    (H : V → V → Prop) (f : V × U → V) (pu : 0 < num U) (unit : (num U:Rat)*α=ρ) :
    available G X H (servedRatio G P O W f) ρ i =
      slotMass G P O W X (mixedBlocks G P L H) f α i := by
  rw [massOfSlots pu G P O W X f H ρ α unit]
  unfold slotMass choices safeList
  rw [show mixedBlocks G P L H i=H i from if_neg main.1.2]

theorem mixedSpecial (li : L i) (heavy : HasHeavy G P L W) (O X : V → Prop)
    (H : V → V → Prop) (f : V × U → V) (unit : (num U:Rat)*α=ρ) :
    (size (safeList G X (sole G P) i):Rat)*ρ =
      slotMass G P O W X (mixedBlocks G P L H) f α i := by
  rw [slotMass,listFull li heavy,Rat.intCast_mul,←unit]
  grind

/-- All heavy list estimates are on available, including the common
service loss. The same fixed assignment leaves each special list intact. -/
theorem mixedFloors (heavy : HasHeavy G P L W) (pu : 0 < num U) (unit : (num U:Rat)*α=ρ)
    (pd : 0 < δ) (py : 0 < y)
    (base : ∀ i, required P L Q i → δ ≤ available G X H (servedRatio G P O W f) ρ i)
    (light : ∀ i, specials G L Q X i → y ≤ (size (safeList G X (sole G P) i):Rat)*ρ) :
    let T := drawn G P L Q X
    let S := specials G L Q X
    let N := available G X H (servedRatio G P O W f) ρ
    let C := mixedBlocks G P L H
    let σ := slotMass G P O W X C f α
    (∀ i, T i → 0 < σ i) ∧
    (∀ i v, T i → C i v → W v → δ ≤ σ i) ∧
    (∀ i, T i → 0 < listFloor S N y i ∧ listFloor S N y i ≤ σ i) := by
  intro T S N C σ
  have h (i : V) (a : required P L Q i) : N i=σ i :=
    mixedRequired a G O W X H f pu unit
  have j (i : V) (a : S i) : y ≤ σ i := by
    have q : (size (safeList G X (sole G P) i):Rat)*ρ=σ i :=
      mixedSpecial a.1 heavy O X H f unit
    rw [←q]
    exact light i a
  have z (i : V) (a : T i) : 0 < listFloor S N y i ∧ listFloor S N y i ≤ σ i := by
    by_cases b : S i
    · rw [listFloor,if_pos b]
      exact ⟨py,j i b⟩
    have t := drawnMain i a b
    rw [listFloor,if_neg b]
    have b₀ : δ ≤ N i := base i t
    rw [←h i t]
    exact ⟨by grind,Rat.le_refl⟩
  refine ⟨?_,?_,z⟩
  · intro i a
    have z₀ := z i a
    grind
  intro i v a b w
  rcases a with e|e
  · rw [←h i e]
    exact base i e
  · exact (mixedAway heavy e.1 v b w).elim

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.mixedFloors
