/- Derived from ShortestShare.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760SpecialShare
import LowTry1760PressureSkip

/-! One charge simultaneously gives a lower bound on every special list
    and reduces the ordinary remnant. No special rows is allowed. -/
noncomputable section
open Classical Private617 FixGraph.Front.Inversion FixGraph.Front.Replacement
namespace FixGraph.Front.Extension
set_option maxHeartbeats 6200000
set_option maxRecDepth 64000

variable {V : Type} [Space V] {G : Graph V} {P L W O X S : V → Prop}
variable {A H : V → V → Prop} {v : Row} {l : V → Rat} {F : V → V → Rat}
variable {r i prev : Nat} {B u ρ e z hi : Rat} {k : V → Int}

theorem Ledger.ordinaryBudget (book : Ledger G P L W A H ρ e v l F)
    (sub : ∀ j, O j → P j) (limit : rows X (collected P F) ≤ z) :
    0 ≤ rows O (fun i => rows X (F i)) ∧ rows O (fun i => rows X (F i)) ≤ z := by
  have nn (j : V) (pj : P j) : 0 ≤ rows X (F j) := qNonneg fun x _ => book.nn j pj x
  refine ⟨qNonneg (fun j oj => nn j (sub j oj)),Rat.le_trans (partOfPool nn sub) ?_⟩
  rw [turnRows P X F]
  exact limit

theorem Pressure.shortestShare (a : Pressure G P L W A H r prev i B u v k l F)
    (hr : 1760 ≤ r)
    (sub : ∀ j, O j → P j) (lit : ∀ j, S j → L j)
    (dis : ∀ j, O j → S j → False) (out : ∀ j x, S j → X x → ¬lightPart G P A j x)
    (limit : rows X (collected P F) ≤ z) (up : z ≤ hi) :
    ∃ w, 0 ≤ w ∧ w ≤ z ∧ rows O (fun j => rows X (F j)) ≤ z-w ∧
      ∀ j, S j → 1-v.a-(size X:Rat)*v.l-paidPeak v (1/1760) hi w ≤
        (size (safeList G X (sole G P) j):Rat)*(r:Rat)⁻¹ := by
  obtain ⟨nn,all⟩ := a.ledger.ordinaryBudget sub limit
  by_cases haveS : ∃ j, S j
  · obtain ⟨j,sj,short⟩ := minOn (fun b => size (safeList G X (sole G P) b)) haveS
    have lj := lit j sj
    have pj := a.stop.sub j lj
    have g : LightGuard v (1/1760) := by
      simpa only [Rat.natCast_ofNat] using lightGuard a.stop.row
    have left := a.ledger.remaining (S:=fun t => t=j) sub
      (fun t h => h.symm ▸ pj) (fun t ot h => dis t ot (h.symm ▸ sj)) limit
    rw [weightedOne] at left
    have pay : rows X (F j) ≤ z := by grind
    have pos : 0 ≤ rows X (F j) := qNonneg fun x _ => a.ledger.nn j pj x
    refine ⟨rows X (F j),pos,pay,left,?_⟩
    intro b sb
    have rp := Rat.natCast_pos.mpr (show 0 < r by omega)
    have pr := Rat.le_of_lt (Rat.inv_pos.mpr rp)
    have unit : (r:Rat)*(r:Rat)⁻¹=1 := Rat.mul_inv_cancel _ (by grind)
    have bound := a.light j lj
    rw [rowDef,Rat.div_def,Rat.intCast_sub,Rat.intCast_natCast] at bound
    have floor := a.ledger.specialShare g pr (by decide +kernel) (quotaOrder a.stop.row)
      lj (fun _ p => out j _ sj p) (Rat.le_trans pay up)
    have least := Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr (short b sb)) pr
    grind
  exact ⟨0,Rat.le_refl,by grind,by grind,fun b h => False.elim (haveS ⟨b,h⟩)⟩

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Pressure.shortestShare
