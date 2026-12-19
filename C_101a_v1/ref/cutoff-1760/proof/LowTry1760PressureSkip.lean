/- Derived from PressureSkip.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760Pressure
import LowTry1760OrdinarySkip
import LowTry1760WeightedRows

/-! Block once, before choosing the load. A special or heavy credit
    spent elsewhere is removed from the ordinary budget. -/
noncomputable section
open Classical Private617 FixGraph.Front.Inversion FixGraph.Front.Replacement
namespace FixGraph.Front.Extension
set_option maxHeartbeats 7800000
set_option maxRecDepth 64000

variable {V : Type} [Space V] {G : Graph V} {P L W O X S : V → Prop}
variable {A H : V → V → Prop} {v : Row} {l : V → Rat} {F : V → V → Rat}
variable {r i prev : Nat} {B u ρ e z : Rat} {k : V → Int}

theorem Ledger.remaining (book : Ledger G P L W A H ρ e v l F)
    (sub : ∀ j, O j → P j) (also : ∀ j, S j → P j)
    (dis : ∀ j, O j → S j → False)
    (limit : rows X (collected P F) ≤ z) :
    rows O (fun i => rows X (F i)) ≤ z-rows S (fun i => rows X (F i)) := by
  let C := fun j => rows X (F j)
  have nn (j : V) (pj : P j) : 0 ≤ C j := qNonneg fun x _ => book.nn j pj x
  have t : rows (fun j => O j ∨ S j) C ≤ rows P C :=
    partOfPool nn fun j h => h.elim (sub j) (also j)
  rw [weightedCut (unionCut dis)] at t
  have h : rows P C ≤ z := by
    unfold C
    rw [turnRows P X F]
    exact limit
  change rows O C ≤ z-rows S C
  grind

theorem Pressure.chooseBlocking (a : Pressure G P L W A H r prev i B u v k l F)
    (hr : 1760 ≤ r) (lit : ∀ j, O j → L j) (X : V → Prop) :
    ∃ skip, Blocking G P O X skip (r:Rat)⁻¹ l := by
  have pr := Rat.inv_pos.mpr (Rat.natCast_pos.mpr (show 0 < r by omega))
  apply blockAll G X (fun j t => a.stop.sub j (lit j t)) (Rat.le_of_lt pr)
  intro j oj
  have g : LightGuard v (1/1760) := by
    simpa only [Rat.natCast_ofNat] using lightGuard a.stop.row
  have l1 := g.low
  have p := g.pw
  have q := (a.ledger.chosen j (lit j oj)).low
  grind

theorem Pressure.outsideOrdinary (a : Pressure G P L W A H r prev i B u v k l F)
    (lit : ∀ j, O j → L j)
    (non : ∀ j x, O j → X x → ¬G.adj x j) :
    ∀ j x, O j → X x → ¬lightPart G P A j x := by
  intro j x oj px t
  apply non j x oj px
  exact t.elim (fun h => h.1) (fun h => (a.removed.toRemoved.assigned j x (lit j oj) h).2.1)

theorem bothCaps (ok : fixed v 1760 i B u = true) :
    capOk v (1/1760) 1 v.p1 = true ∧ capOk v (1/1760) 2 v.p2 = true := by
  simp only [fixed,Bool.and_eq_true] at ok
  have h := ok.1.1.1.1.1.1.1.1.1.1.1.1.1.1
  clear ok
  simpa only [Rat.natCast_ofNat] using h

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Ledger.remaining
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Pressure.chooseBlocking
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.bothCaps
