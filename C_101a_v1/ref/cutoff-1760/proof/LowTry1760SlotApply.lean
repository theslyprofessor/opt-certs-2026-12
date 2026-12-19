/- Derived from SlotApply.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760SlotQuoted
import LowTry1760SlotSettle
import LowTry1760PairOffers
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


variable {N π : V → Rat} {w : Rat}

/-- The direct and tilted checks are both estimates of the same actual
numerator matrix at their stated width. -/
theorem Pressure.pairApply (a : Pressure G P L W A H n prev i B u v k l F)
    (hr : 1760 ≤ n) (frame : Frame G P (n:Int)) (tg : Tangents G (n:Int))
    (small : size (specials G L Q X) ≤ 2) (lo : 0 ≤ w) (hi : w ≤ v.s) :
    let K := ((v.n+i:Nat):Int)
    let R := (n:Rat)⁻¹
    let S := specials G L Q X
    let T := drawn G P L Q X
    let O := resting G L Q X
    let δ := doubleMinimum v B u K
    let J := required P L Q
    let N₀ := rawMatrix G P L H (rawSlots G P L O W X H f α)
    LossMixture J δ (1-2*v.s-1/1760) N π →
    (∀ t t', J t → J t' → t≠t' → δ+(1-2*v.s) ≤ N t + N t') →
    ReadyOffers G P L S T O W X skip H m d f (rowService G P W n v 2 v.p2 l)
      α R (serviceBudget v B u K 2 v.p2) →
    scaledTerms T S N δ (pairWidth v (1/1760) w) N₀ + remnant v (1/1760) 2 v.p2 (v.s-w) < δ := by
  intro K R S T O δ J N₀ mixture joint z
  have jp : ((2:Rat)=1 ∧ v.p2=v.p1) ∨ ((2:Rat)=2 ∧ v.p2=v.p2) := Or.inr ⟨rfl,rfl⟩
  obtain ⟨alloc,linear⟩ := a.allocate hr frame tg jp small
  obtain ⟨labels,numH⟩ := a.labelRows frame
  have bill := alloc.completeCharge numH (j:=2) (Or.inr rfl) linear
  rw [labels] at bill
  have cost : fullCross G P L S H (rowService G P W n v 2 v.p2 l) R ≤ pairedCost v B u K :=
    bill

  have atWidth (y extra : Rat) (py : 0 < y) (check : pairedQuote v B u K y extra) :
      scaledTerms T S N δ y N₀ + extra < δ := by
    apply z.pairOffers alloc numH cost (E:=1-2*v.s) mixture joint
      (fun _ j => j.1) (fun i ti si => drawnMain i ti si) py
    rw [labels]
    exact check
  obtain ⟨pf,ord,first,last⟩ := pairAcceptance a.stop.checked
  have pF : 0 < pairFull v := by grind
  have floor (t : V) (ht : T t) (hs : ¬ S t) : δ ≤ N t := mixture.minimum (drawnMain t ht hs)
  obtain ⟨s,q⟩ := alloc.basis.duoFlow (z.flow alloc.basis.heavy) mixture.positive small floor
  have g : LightGuard v (1/1760) := lightGuard a.stop.row
  exact pairTransition g (by decide +kernel) (regularOfRow a.stop.row jp).1
    (bothCaps a.stop.checked).2 lo hi pf pF (Rat.le_of_lt mixture.positive) s.1 q.1
    (atWidth _ _ pf first) (atWidth _ _ pF last)

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Pressure.pairApply
