/- Derived from SlotReady.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760SlotPayment
import LowTry1760SlotClose
import LowTry1760ReadyOffers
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

variable {M : V → Rat} {D capM : Rat}

/-- The single object passed to both pricing methods. -/
theorem PaidRun.ready (b : PaidRun G P L Q X W skip M m d f α ρ D)
    (pm : ∀ t, L t → 0 ≤ M t) (sum : rows L M ≤ capM)
    (z : Slots G P (resting G L Q X) W skip (drawn G P L Q X)
      (mixedBlocks G P L H) m d f)
    (ready : ∀ i, drawn G P L Q X i →
      0 < slotMass G P (resting G L Q X) W X (mixedBlocks G P L H) f α i) :
    ReadyOffers G P L (specials G L Q X) (drawn G P L Q X) (resting G L Q X)
      W X skip H m d f M α ρ capM := by
  refine ⟨z,b.positive,b.unit,ready,fun _ a => Or.inr a,fun _ a => a.1,
    ?_,pm,sum,fun i a => ⟨a.1,b.ordinary i a⟩⟩
  intro i a li
  exact a.resolve_left (fun h => h.1.2 li)

theorem PaidRun.crossingNN
    (z : ReadyOffers G P L (specials G L Q X) (drawn G P L Q X) (resting G L Q X)
      W X skip H m d f M α ρ capM) :
    let F := rawSlots G P L (resting G L Q X) W X H f α
    ∀ i j, drawn G P L Q X i → drawn G P L Q X j →
      0 ≤ flowCost G P (mixedBlocks G P L H) F i j := by
  intro F i j hi hj
  have nn (i x : V) (a : drawn G P L Q X i) : 0 ≤ F i x := slotRawNN z.pr (z.ready i a) x
  exact flowNN nn hi hj

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.PaidRun.ready
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.PaidRun.crossingNN
