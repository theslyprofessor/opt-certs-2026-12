/- Derived from ZeroLoad.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760TermBounds
import LowTry1760CapLong
import LowTry1760CapShort
import LowTry1760PrefixW
noncomputable section
open Classical Private617
namespace FixGraph.Front.Replacement
open FixGraph.Front.Inversion
set_option maxHeartbeats 3800000
set_option maxRecDepth 60000

def allowance (v : Row) (e a m : Rat) :=
  min (load v e 0 v.p0).cap ((load v e 0 v.p0).c * (a+m))

theorem allowanceNonneg {v : Row} {e a m : Rat} (g : ZeroGuards v e)
    (pa : 0 ≤ a) (pm : 0 ≤ m) : 0 ≤ allowance v e a m :=
  leMinCaps (positiveTerms g).1
    (Rat.mul_nonneg (positiveTerms g).2 (show 0 ≤ a+m by grind))

theorem allowanceCap {v : Row} {e a m : Rat} (g : ZeroGuards v e)
    (u : 0 ≤ v.mult) : v.mult*allowance v e a m ≤ 1 :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (minCaps _ _).1 u)
    (Rat.le_of_lt g.scaled)

private theorem testedLong {v : Row} {e h m z a C c : Rat}
    (g : ZeroGuards v e)
    (data : PrefixData v e h m z a)
    (wide : v.V < z) (zp : 0 ≤ z) (pos : 0 < h) (cp : 0 ≤ C) (u : 0 ≤ c)
    (large : large0 v.a v.m v.V (1-v.V-v.p) (1-(v.m+e)/2) ≤ C)
    (other : other0 v.a v.m v.V (1-v.V-v.p) (1-(v.m+e)/2) ≤ c)
    (base : 1/(1-(v.m+e)/2) ≤ c) :
    h ≤ z*C ∧ h ≤ z*(c*(a+m)) := by
  let b := 1-(v.m+e)/2
  let X := 1-v.V-v.p
  let T := v.a/v.m
  have p := g.mass
  have q := g.pos
  have pt : 0 < T := by
    unfold T; rw [Rat.div_def]
    exact Rat.mul_pos q (Rat.inv_pos.mpr p)
  have ratio : v.m*T=v.a := by
    rw [Rat.mul_comm]
    exact Rat.div_mul_cancel (by grind)
  have pv := ltChain g.w g.V
  have vb := g.below
  have p0 := (divRight (ltChain pv vb)).mp base
  by_cases pr : b-v.V<X ∧ v.V < b-T
  · obtain ⟨p1,p2,k1,k2⟩ := improvedBounds (Rat.le_of_lt g.pos) pt pr pv g.pV large other
    have test : v.m*T ≤ X*(2-2*v.V-2*X-e) := by
      rw [ratio]
      have l := g.testV
      have e0 := Rat.mul_nonneg g.e0 (Rat.le_of_lt g.pV)
      unfold X
      grind
    have tt : T < X := by grind
    exact longImproved zp wide pos data.top data.bound data.lo data.cap ratio pt tt
      rfl pr.2 test cp u p0 p1 p2 k1 k2 (data.long wide)
  · obtain ⟨p2,ks,kd⟩ := ordinaryBounds pr pv vb large other
    exact longOrdinary zp wide pos data.top data.bound data.lo data.cap ratio pt vb
      rfl cp u p0 p2 ks kd (data.long wide)

/-- Both budgets in the checker's zero-blocker load hold on *every*
actual width prefix, including all demands tied at its endpoint. -/
theorem prefixRow {v : Row} {e h m z a : Rat} (g : ZeroGuards v e)
    (data : PrefixData v e h m z a) :
    h ≤ z*allowance v e a m := by
  let C := (load v e 0 v.p0).cap
  let c := (load v e 0 v.p0).c
  have zp := Rat.le_trans (Rat.le_of_lt g.w) data.wide
  have cp : 0 ≤ C := (positiveTerms g).1
  have u : 0 ≤ c := (positiveTerms g).2
  have mt := data.top
  have h0 := data.nn
  by_cases hp : 0 < h
  · let b := 1-(v.m+e)/2
    let X := 1-v.V-v.p
    have eC : C = max (tiny0 v) (max (large0 v.a v.m v.V X b) (v.m/b)) := (zeroTerms v e).2
    have ec : c = max (1+max (v.p0/v.w) (v.p/v.V)) (max (1/b) (other0 v.a v.m v.V X b)) :=
      (zeroTerms v e).1
    have pair : h ≤ z*C ∧ h ≤ z*(c*(a+m)) := by
      by_cases short : z ≤ v.V
      · have p : tiny0 v ≤ C := by rw [eC]; exact (maxBoth _ _).1
        have q : 1+max (v.p0/v.w) (v.p/v.V) ≤ c := by rw [ec]; exact (maxBoth _ _).1
        obtain ⟨k0,k1,s0,s1⟩ := tinyBounds g p q
        exact shortPrefix g.testW g.testV g.pad g.V g.pV data.wide short zp data.cap
          data.lo h0 mt cp u k0 k1 s0 s1 (data.short short)
      · apply testedLong g data (by grind) zp hp cp u
        · rw [eC]
          exact Rat.le_trans (maxBoth _ _).1 (maxBoth _ _).2
        · rw [ec]
          exact Rat.le_trans (maxBoth _ _).2 (maxBoth _ _).2
        · rw [ec]
          exact Rat.le_trans (maxBoth _ _).1 (maxBoth _ _).2
    change h ≤ z*(if C ≤ c*(a+m) then C else c*(a+m))
    split
    · exact pair.1
    · exact pair.2
  · have z0 := Rat.mul_nonneg zp (allowanceNonneg g data.lo (Rat.le_trans h0 mt))
    grind

end FixGraph.Front.Replacement
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.prefixRow
