/- Derived from CostBridge.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760DebitLaw
import LowTry1760PriceReal

noncomputable section
open Classical Private617
namespace FixGraph.Front.Extension
open Replacement Inversion
set_option maxHeartbeats 7000000
set_option maxRecDepth 64000
variable {V : Type} [Space V] {G : Graph V} {P L W : V → Prop} {r prev i : Nat}
variable {u B : Rat} {v : Row} {k : V → Int} {l : V → Rat} {A H : V → V → Prop}
variable {F : V → V → Rat}

theorem offRates (ok : rowOK v 1760 prev B = true) :
    let e : Rat := 1/1760
    let a := lower v e+v.p1
    let b := 2*lower v e+v.p2
    0 ≤ a ∧ a < 1 ∧ (load v e 1 v.p1).off = a/(1-a) ∧
    0 ≤ b ∧ b < 1 ∧ (load v e 2 v.p2).off = b/(1-b) := by
  intro e a b
  have gu : LightGuard v e := by simpa only [Rat.natCast_ofNat] using lightGuard ok
  have q := gu.low
  have h := gu.high
  have g := gu.pw
  simp only [rowOK,Bool.and_eq_true,decide_eq_true_eq,sparse,Rat.natCast_ofNat] at ok
  have t := ok.1.1.1.1
  clear ok
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,two,_,_,_,_,_,_,_,p0,p1,p2,p3,endp,_⟩ := t
  have pos : 0 < v.l := by grind
  have e0 : 0 ≤ e := by decide +kernel
  have first : 1*v.l ≠ 0 := by grind
  have next : 2*v.l ≠ 0 := by grind
  change e ≤ v.p0 at p0
  unfold a b
  refine ⟨by grind,by grind,?_,by grind,by grind,?_⟩
  · change (if 1*v.l=0 then 0 else (1*lower v e+v.p1)/(1-1*lower v e-v.p1)) = _
    rw [if_neg first,Rat.one_mul,show 1-lower v e-v.p1 = 1-(lower v e+v.p1) by grind]
  · change (if 2*v.l=0 then 0 else (2*lower v e+v.p2)/(1-2*lower v e-v.p2)) = _
    rw [if_neg next,show 1-2*lower v e-v.p2 = 1-(2*lower v e+v.p2) by grind]

theorem Pressure.pairCosts (a : Pressure G P L W A H r prev i B u v k l F)
    (hr : 1760 ≤ r) (n : num V = (r:Int)*r+1) (frame : Frame G P (r:Int))
    (f : V → Rat)
    (one : ∀ j, L j → f j + chargeDown G P A r j ≤
        rowDef G P r j * (load v (1/1760) 2 v.p2).off)
    (two : ∀ j, L j → f j ≤ rowDemand G W r j) :
    let K := ((v.n+i:Nat):Int)
    rows L f ≤ doubleCost v B u K + widthDelta W r K := by
  intro K
  obtain ⟨lo,hi,cap⟩ := a.lossLines hr n frame _ f one two
  obtain ⟨_,_,_,p,q,y⟩ := offRates a.stop.row
  exact PowerTwo p q y (maxBoth _ _).2 lo hi cap

theorem Pressure.lastNN (a : Pressure G P L W A H r prev i B u v k l F) :
    let K := ((v.n+i:Nat):Int)
    0 ≤ lastX v B u K := by
  intro K
  have g := a.balance
  have t : 0 ≤ Replacement.budget v B u K := Rat.le_trans (qNonneg g.debit) g.cap
  have p : 0 ≤ (firstOffer v B u K).2 := Rat.le_trans t (minCaps _ _).1
  have ok := a.stop.row
  simp only [rowOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,xp,_⟩ := ok.1.1.1.1
  have small : (1:Rat)/1760 < 1 := by decide +kernel
  exact leMinCaps (leMinCaps (Rat.le_of_lt xp) (sideNN small p)) (sideNN small t)

theorem Pressure.oneCosts (a : Pressure G P L W A H r prev i B u v k l F)
    (hr : 1760 ≤ r) (n : num V = (r:Int)*r+1) (frame : Frame G P (r:Int))
    (f : V → Rat)
    (one : ∀ j, L j → f j + chargeDown G P A r j ≤
        rowDef G P r j * (load v (1/1760) 1 v.p1).off)
    (two : ∀ j, L j → f j ≤ rowDemand G W r j) :
    let K := ((v.n+i:Nat):Int)
    rows L f ≤ singleCost v B u K - max 0 (-widthDelta W r K) := by
  intro K
  obtain ⟨lo,hi,cap⟩ := a.lossLines hr n frame _ f one two
  obtain ⟨p,q,y,_⟩ := offRates a.stop.row
  have nn : 0 ≤ lastX v B u K := a.lastNN
  have up : widthDelta W r K ≤ lastX v B u K := a.prices.2.1
  have h : widthDelta W r K + max 0 (-widthDelta W r K) ≤ lastX v B u K := by
    change widthDelta W r K + (if 0 ≤ -widthDelta W r K then -widthDelta W r K else 0) ≤ _
    split <;> grind
  exact PowerOne p q y lo hi cap h

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Pressure.pairCosts
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Pressure.oneCosts
