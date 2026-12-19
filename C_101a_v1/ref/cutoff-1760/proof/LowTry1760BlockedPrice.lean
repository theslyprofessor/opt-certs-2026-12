/- Derived from BlockedPrice.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760ChargedPrefix

/-! The loss line after subtracting actual light-row assignments. -/
noncomputable section
open Classical Private617 FixGraph.Front.Inversion FixGraph.Front.Replacement
namespace FixGraph.Front.Extension
set_option maxHeartbeats 5000000
set_option maxRecDepth 60000

variable {V : Type} [Space V] {G : Graph V} {P L W : V → Prop}
variable {A H : V → V → Prop} {v : Row} {l : V → Rat} {F : V → V → Rat}
variable {r n prev : Nat} {B u e j p d m D : Rat} {k : V → Int} {i : V}

theorem blockedBounds :
    blockedLoss v e j p d m D + D ≤ d*(load v e j p).off ∧
    blockedLoss v e j p d m D ≤ m := by
  unfold blockedLoss
  obtain ⟨a,b⟩ := minCaps m (d*(load v e j p).off-D)
  exact ⟨by grind,a⟩

theorem cutPrice {x w f : Rat}
    (wx : w ≤ x) (px : x < 1) (fw : f*(1-w) = 1) :
    0 ≤ x/(1-x)+1-f := by
  have t : x/(1-x)*(1-x)=x := Rat.div_mul_cancel (by grind)
  have pf : 0 ≤ f := by
    apply canR (show 0 < 1-w by grind)
    grind
  have s := Rat.mul_le_mul_of_nonneg_left wx pf
  apply canR (show 0 < 1-x by grind)
  grind

theorem rowCutPrice (ok : rowOK v 1760 prev B = true)
    (jp : j=1 ∧ p=v.p1 ∨ j=2 ∧ p=v.p2) :
    let s := j*lower v (1/1760)
    0 ≤ (s+p)/(1-s-p)+1-1/(1-v.w-v.p0) ∧
    (load v (1/1760) j p).off = (s+p)/(1-s-p) := by
  intro s
  have g : LightGuard v (1/1760) := by simpa only [Rat.natCast_ofNat] using lightGuard ok
  have low := g.low
  have wh := g.pw
  have hi := g.high
  have eq := g.factor
  simp only [rowOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,top,_,_,_,_,_,_,_,
    _,p1,p12,p2,room,_⟩ := ok.1.1.1.1
  clear ok
  have first : j*v.l ≠ 0 := by rcases jp with ⟨rfl,_⟩|⟨rfl,_⟩ <;> grind
  have q : v.w+v.p0 ≤ s+p ∧ s+p < 1 := by
    unfold s
    rcases jp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> grind
  constructor
  · rw [show 1-s-p=1-(s+p) by grind]
    apply cutPrice q.1 q.2
    rw [show 1-(v.w+v.p0)=1-v.w-v.p0 by grind]
    exact eq
  · change (if j*v.l=0 then 0 else (s+p)/(1-s-p)) = _
    rw [if_neg first]

theorem Pressure.blockedPrice (a : Pressure G P L W A H r prev n B u v k l F)
    (hr : 1760 ≤ r) (frame : Frame G P (r:Int)) (li : L i)
    (jp : j=1 ∧ p=v.p1 ∨ j=2 ∧ p=v.p2) :
    let d := rowDef G P r i
    let D := chargeDown G P A r i
    let s := j*lower v (1/1760)
    let rate := (s+p)/(1-s-p)+1-1/(1-v.w-v.p0)
    0 ≤ rate ∧ d*rate ≤ d*(load v (1/1760) j p).off-D := by
  intro d D s rate
  obtain ⟨nn,eq⟩ := rowCutPrice a.stop.row jp
  have upper : d+D ≤ d*factorL v := (a.chargeUpper hr frame li).2.2
  refine ⟨nn,?_⟩
  rw [eq]
  unfold rate s
  unfold factorL at upper
  grind

theorem Pressure.blockedLossNN (a : Pressure G P L W A H r prev n B u v k l F)
    (hr : 1760 ≤ r) (frame : Frame G P (r:Int)) (li : L i)
    (jp : j=1 ∧ p=v.p1 ∨ j=2 ∧ p=v.p2) :
    0 ≤ blockedLoss v (1/1760) j p (rowDef G P r i)
      (rowDemand G W r i) (chargeDown G P A r i) := by
  obtain ⟨nn,cap⟩ := a.blockedPrice hr frame li jp
  have rp : 0 < (r:Rat) := Rat.natCast_pos.mpr (by omega)
  apply leMinCaps _ (Rat.le_trans (Rat.mul_nonneg (a.chargeUpper hr frame li).1 nn) cap)
  rw [rowDemand,Rat.div_def]
  exact Rat.mul_nonneg (Rat.intCast_nonneg.mpr (sz _)) (Rat.le_of_lt (Rat.inv_pos.mpr rp))

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Pressure.blockedPrice
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Pressure.blockedLossNN
