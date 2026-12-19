/- Derived from SlotSettle.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760SlotReady
import LowTry1760PressureRisk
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
open Private617

variable {n i prev : Nat} {B u j p D z capM : Rat} {v : Row} {k : V → Int}
variable {l M : V → Rat} {A : V → V → Prop} {F : V → V → Rat}

/-- With a common realized assignment and the two list minima, the
unary term is discharged. The remaining obligation concerns the fixed
numerator matrix, scaled with the unmodified heavy list masses. -/
theorem Pressure.settle (a : Pressure G P L W A H n prev i B u v k l F)
    (hr : 1760 ≤ n) (frame : Frame G P (n:Int)) (bound : cap G (allV V) (n:Int))
    (need : Needed G P L X Q (n:Int)) (arg : (j=1 ∧ p=v.p1) ∨ (j=2 ∧ p=v.p2))
    (block : Blocking G P (resting G L Q X) X skip (n:Rat)⁻¹ l)
    (run : PaidRun G P L Q X W skip M m d f α (n:Rat)⁻¹ D)
    (pay : ∀ b, L b → ServiceCap v (1/1760) j p (l b) (M b))
    (sum : rows L M ≤ capM) (limit : rows (resting G L Q X) (fun b => rows X (F b)) ≤ z)
    (pd : 0 < δ) (py : 0 < y)
    (base : ∀ b, required P L Q b →
      δ ≤ available G X H (servedRatio G P (resting G L Q X) W f) (n:Rat)⁻¹ b)
    (light : ∀ b, specials G L Q X b → y ≤ (size (safeList G X (sole G P) b):Rat)*(n:Rat)⁻¹) :
    let O := resting G L Q X
    let T := drawn G P L Q X
    let S := specials G L Q X
    let N := available G X H (servedRatio G P O W f) (n:Rat)⁻¹
    let R := rawSlots G P L O W X H f α
    (ReadyOffers G P L S T O W X skip H m d f M α (n:Rat)⁻¹ capM →
      scaledTerms T S N δ y (flowCost G P (mixedBlocks G P L H) R) +
        remnant v (1/1760) j p z < δ) → False := by
  intro O T S N R price
  apply need.close (extra:=remnant v (1/1760) j p z) bound frame a.stop.sub
    a.removed.toRemoved.heavy a.opt.split run.service run.copies run.positive run.unit
    pd py base light
  · intro s q t
    exact a.unaryRisk hr arg block (fun _ o => o.1) (fun _ _ o x => o.2.2 _ x)
      (fun b o => pay b o.1) limit s run.positive run.unit q run.ordinary t
  · intro s q
    exact price (run.ready (fun b h => (pay b h).nn) sum s q)

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Pressure.settle
