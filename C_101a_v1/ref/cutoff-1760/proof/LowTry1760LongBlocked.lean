/- Derived from LongBlocked.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760LongTerms
import LowTry1760BlockedPrice

/-! Charge every long prefix with the same loss, even when fewer vertices
are lost than the row discount allows. -/
noncomputable section
open Classical Private617
namespace FixGraph.Front.Extension
open Replacement Inversion
set_option maxHeartbeats 4500000
set_option maxRecDepth 64000

variable {v : Row} {e j p m h a z D l Y : Rat}

theorem putLoss {C : Rat} (top : h ≤ m)
    (lower : a*mark v e j p ≤ a*(load v e j p).off-D)
    (ny : 0 ≤ Y) (nc : 0 ≤ C)
    (paid : h ≤ a*mark v e j p+Y*C) :
    h ≤ blockedLoss v e j p a m D + Y*C := by
  have n := Rat.mul_nonneg ny nc
  have t := leMinCaps (show h-Y*C ≤ m by grind)
    (show h-Y*C ≤ a*(load v e j p).off-D by grind)
  unfold blockedLoss
  grind

theorem longRate (g : ZeroGuards v e) (marked : Marked v e j p)
    (data : PrefixData v e h m z a) (wide : v.V < z) (pos : 0 < h)
    (pr : 0 ≤ mark v e j p)
    (lower : a*mark v e j p ≤ a*(load v e j p).off-D)
    (le : l ≤ v.l) (yn : 0 ≤ Y) (yw : z-j*l ≤ Y) :
    BlockedRate v e j p l a m D h Y := by
  let K := load v e j p
  have f := makeShape g data wide pos
  obtain ⟨ab,ac,un,uc,af,atp⟩ := marked.terms
  have vv := marked.room
  have q := Rat.mul_le_mul_of_nonneg_left le (Rat.le_of_lt marked.pos)
  have wd : z-j*v.l ≤ Y := by grind
  have nh := data.nn
  have ht := data.top
  have ap := data.lo
  have n := marked.activ
  have mp : 0 ≤ m := Rat.le_trans nh ht
  obtain ⟨cc,hc⟩ := f.absCap pr vv wd ab ac
  obtain ⟨cu,hu⟩ := f.unitCap pr vv wd un uc
  obtain ⟨ca,ha⟩ := f.affineCap pr vv wd n af atp
  have cp : 0 ≤ K.c*(a+m) := Rat.mul_nonneg cu (by grind)
  have aq : 0 ≤ K.base*m+K.perA*a := by
    have w : 0 ≤ K.base*m := Rat.mul_nonneg ca mp
    have y : 0 ≤ K.perA*a := Rat.mul_nonneg n ap
    grind
  refine ⟨putLoss ht lower yn cc hc,putLoss ht lower yn cp hu,putLoss ht lower yn aq ha,?_⟩
  intro _
  obtain ⟨b,c⟩ := discountedTerms v e j p l
  obtain ⟨w,t⟩ := f.absCap pr (show j*l < v.V by grind) yw b c
  exact putLoss ht lower yn w t

variable {V : Type} [Space V] {G : Graph V} {P L W : V → Prop} {r prev n : Nat}
variable {u B : Rat} {k : V → Int} {ell : V → Rat} {A H : V → V → Prop}
variable {F : V → V → Rat} {i x : V}

theorem Pressure.longBlocked (b : Pressure G P L W A H r prev n B u v k ell F)
    (hr : 1760 ≤ r) (frame : Frame G P (r:Int)) (li : L i) (wx : demand G W i x)
    (jp : j=1 ∧ p=v.p1 ∨ j=2 ∧ p=v.p2)
    (wide : v.V < (width G P i x:Rat)/(r:Rat))
    (yn : 0 ≤ Y) (yw : (width G P i x:Rat)/(r:Rat)-j*ell i ≤ Y) :
    BlockedRate v (1/1760) j p (ell i) (rowDef G P r i) (rowDemand G W r i)
      (chargeDown G P A r i) ((size (through G P W i x):Rat)/(r:Rat)) Y := by
  have g := zeroGuards b.stop.row
  have t := prefixData hr frame b.stop b.light b.removed.toRemoved b.slots li wx.1 wx.2
  rw [Rat.natCast_ofNat] at g t
  obtain ⟨pr,hw⟩ := b.blockedPrice hr frame li jp
  have u₀ : 1 ≤ size (through G P W i x) := notEmpty (x:=x) ⟨wx.1,wx.2,Int.le_refl _⟩
  have q := Rat.intCast_le_intCast.mpr u₀
  rw [Rat.intCast_ofNat] at q
  have hpos : 0 < (size (through G P W i x):Rat)/(r:Rat) := by
    rw [Rat.div_def]
    exact Rat.mul_pos (by grind) (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (by omega)))
  exact longRate g (markedRow b.stop.row jp) t wide hpos pr hw (b.ledger.chosen i li).high yn yw

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Pressure.longBlocked
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.longRate
