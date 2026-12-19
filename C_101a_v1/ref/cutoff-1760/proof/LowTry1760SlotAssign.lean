/- Derived from SlotAssign.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760SlotAllocation
import LowTry1760SlotPayment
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


def CompleteBlocks (G : Graph V) (P L Q X W skip : V → Prop) (A : V → V → Prop)
    (n : Nat) (v : Row) (j p : Rat) (l : V → Rat) :=
  ∀ t x, resting G L Q X t → demand G W t x →
    BlockedRate v (1/1760) j p (l t) (rowDef G P n t) (rowDemand G W n t)
      (chargeDown G P A n t) ((size (through G P W t x):Rat)/(n:Rat))
      ((size (offeredList G P skip t x):Rat)*(n:Rat)⁻¹)

/-- Use the four pointwise bounds on residual width to build an actual
integer service on equally weighted copies. -/
theorem Pressure.assign (a : Pressure G P L W A H n prev i B u v k l F)
    (hr : 1760 ≤ n) (nv : num V = (n:Int)*n+1) (frame : Frame G P (n:Int))
    (arg : (j=1 ∧ p=v.p1) ∨ (j=2 ∧ p=v.p2))
    (paid : CompleteBlocks G P L Q X W skip A n v j p l) :
    let K := ((v.n+i:Nat):Int)
    let M := rowService G P W n v j p l
    ∃ (N : Nat) (m d : V → Int) (f : V × Fin N → V) (α : Rat),
      PaidRun G P L Q X W skip M m d f α (n:Rat)⁻¹ (lossCap W n v B u K j) := by
  intro K M
  let loss := fun t => blockedLoss v (1/1760) j p (rowDef G P n t) (rowDemand G W n t)
    (chargeDown G P A n t)
  refine a.paidRun hr nv frame arg (loss:=loss)
    (fun t lt => (a.serviceCap hr frame arg t lt).nn)
    (fun _ lt => a.blockedLossNN hr frame lt arg)
    (fun _ _ => blockedBounds.1) (fun _ _ => blockedBounds.2) ?_
  intro t x rt wx adj
  have total := (paid t x rt ⟨wx,adj⟩).combine
  rw [Rat.div_def] at total
  rw [Rat.add_comm]
  exact total

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Pressure.assign
