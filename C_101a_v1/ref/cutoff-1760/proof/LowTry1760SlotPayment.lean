/- Derived from SlotPayment.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760CostBridge
import LowTry1760SlotService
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

variable {n i prev : Nat} {B u j p D : Rat} {v : Row} {k : V → Int}
variable {l M loss : V → Rat} {A : V → V → Prop} {F : V → V → Rat}

/-- The same assignment witnesses all direct and unary estimates. -/
structure PaidRun (G : Graph V) (P L Q X W skip : V → Prop) (M : V → Rat)
    (m d : V → Int) (f : V × U → V) (α ρ D : Rat) : Prop where
  copies : 0 < num U
  positive : 0 ≤ α
  unit : (num U:Rat)*α=ρ
  service : OfferedService G P (resting G L Q X) W skip m d f
  ordinary : ∀ i, resting G L Q X i → 0 ≤ m i ∧ (m i:Rat) ≤ (num U:Rat)*M i
  served : Served W (servedRatio G P (resting G L Q X) W f) ρ D

def lossCap (W : V → Prop) (n : Nat) (v : Row) (B u : Rat) (K : Int) (j : Rat) :=
  if j=1 then singleCost v B u K - max 0 (-widthDelta W n K)
  else doubleCost v B u K + widthDelta W n K

theorem Pressure.paidRun (a : Pressure G P L W A H n prev i B u v k l F)
    (hr : 1760 ≤ n) (nv : num V = (n:Int)*n+1) (frame : Frame G P (n:Int))
    (arg : (j=1 ∧ p=v.p1) ∨ (j=2 ∧ p=v.p2))
    (pm : ∀ t, L t → 0 ≤ M t) (pos : ∀ t, L t → 0 ≤ loss t)
    (quota : ∀ t, L t → loss t+chargeDown G P A n t ≤
        rowDef G P n t * (load v (1/1760) j p).off)
    (demand : ∀ t, L t → loss t ≤ rowDemand G W n t)
    (paid : ∀ t x, resting G L Q X t → W x → G.adj x t →
      (size (through G P W t x):Rat)*(n:Rat)⁻¹ ≤
      (size (offeredList G P skip t x):Rat)*(n:Rat)⁻¹*M t+loss t) :
    let K := ((v.n+i:Nat):Int)
    ∃ (N : Nat) (m d : V → Int) (f : V × Fin N → V) (α : Rat),
      PaidRun G P L Q X W skip M m d f α (n:Rat)⁻¹ (lossCap W n v B u K j) := by
  intro K
  have lim : rows L loss ≤ lossCap W n v B u K j := by
    unfold lossCap
    rcases arg with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [if_pos rfl]
      exact a.oneCosts hr nv frame loss quota demand
    · rw [if_neg (show (2:Rat)≠1 by decide +kernel)]
      exact a.pairCosts hr nv frame loss quota demand
  have pr := Rat.inv_pos.mpr (Rat.natCast_pos.mpr (show 0 < n by omega))
  obtain ⟨N,m,d,f,α,pn,z,u,s,o,b⟩ :=
    restingService frame a.stop.sub a.removed.toRemoved.heavy pm pos pr lim paid
  exact ⟨N,m,d,f,α,pn,z,u,s,o,b⟩

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Pressure.paidRun
