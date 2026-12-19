/- Derived from ShortBlocked.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760BlockedShort

/-! All four short-prefix bounds for the same chosen row threshold,
    assignment excess, and loss. -/
noncomputable section
open Classical Private617 FixGraph.Front.Inversion FixGraph.Front.Replacement
namespace FixGraph.Front.Extension
set_option maxHeartbeats 6200000
set_option maxRecDepth 64000

variable {V : Type} [Space V] {G : Graph V} {P L W : V → Prop}
variable {A H : V → V → Prop} {v : Row} {l : V → Rat} {F : V → V → Rat}
variable {r n prev : Nat} {B u j p Y : Rat} {k : V → Int} {x i : V}

theorem Pressure.shortBlocked (a : Pressure G P L W A H r prev n B u v k l F)
    (hr : 1760 ≤ r) (frame : Frame G P (r:Int))
    (li : L i) (wx : demand G W i x) (jp : j=1 ∧ p=v.p1 ∨ j=2 ∧ p=v.p2)
    (short : (width G P i x:Rat)/(r:Rat) ≤ v.V) (yn : 0 ≤ Y)
    (yw : (width G P i x:Rat)/(r:Rat)-j*l i ≤ Y) :
    BlockedRate v (1/1760) j p (l i) (rowDef G P r i) (rowDemand G W r i)
      (chargeDown G P A r i) ((size (through G P W i x):Rat)/(r:Rat)) Y := by
  let e : Rat := 1/1760
  let s := j*lower v e
  let d := rowDef G P r i
  let D := chargeDown G P A r i
  let h := (size (through G P W i x):Rat)/(r:Rat)
  let z := (width G P i x:Rat)/(r:Rat)
  have ok := a.stop.row
  have g : LightGuard v e := by simpa only [Rat.natCast_ofNat] using lightGuard ok
  have label := a.ledger.chosen _ li
  have pm := prefixData hr frame a.stop a.light a.removed.toRemoved a.slots li wx.1 wx.2
  have hp : 0 ≤ h := pm.nn
  have nd : 0 ≤ d := pm.lo
  have dd : 0 ≤ D := (a.chargeUpper hr frame li).2.1
  have paid := (a.chargeUpper hr frame li).2.2
  have t := a.shortCharged hr frame li wx short
  have off := (rowCutPrice ok jp).2
  have rule : v.Q*(l i-lower v e) ≤ ramp v e z := by
    have eq : z = missed G (sole G P i) (r:Rat)⁻¹ x := by
      change (width G P i x:Rat)/(r:Rat) = (width G P i x:Rat)*(r:Rat)⁻¹
      rw [Rat.div_def]
    rw [eq]
    exact label.cap x wx (by rw [←eq]; exact short)
  simp only [rowOK,Bool.and_eq_true,decide_eq_true_eq,sparse,Rat.natCast_ofNat] at ok
  have up : v.a < 2*(v.p-e)*(1-v.V-v.p) := ok.1.1.2
  have lo : v.a < 2*(p-e)*(1-s-p) := by
    unfold s
    rcases jp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rw [Rat.one_mul]; exact ok.1.2
    exact ok.2
  obtain ⟨_,q,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,top,vb,_,_,_,_,_,_,
    p0,p1,p12,p2,room,_⟩ := ok.1.1.1.1
  clear ok
  have ep : e ≤ p := by change e ≤ v.p0 at p0; grind
  have pp : p ≤ v.p := by grind
  have cas : j=1 ∨ j=2 := by grind
  have sv : s < v.V := by
    have l0 := g.high
    have l1 := g.low
    have pos := g.pw
    unfold s
    rcases cas with rfl|rfl <;> grind
  obtain ⟨first,second⟩ := interceptBound pm.top sv pp (by grind) ep lo up off short
    (show 0 ≤ h+d+D by grind) nd t
  exact shortService g cas q top vb (by grind) pp label.low label.high rule short yn yw
    nd pm.cap hp pm.top dd paid first second rfl

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Pressure.shortBlocked
