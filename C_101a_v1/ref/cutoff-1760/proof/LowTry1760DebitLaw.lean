/- Derived from DebitLaw.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760Pressure
import LowTry1760Offers
import LowTry1760CountRows

/-! One common loss budget, evaluated at the intersection of the demand
    and quota lines. The intercept for the pair includes the signed excess. -/
noncomputable section
open Classical Private617
namespace FixGraph.Front.Extension
open Replacement Inversion
set_option maxHeartbeats 4400000
set_option maxRecDepth 64000

variable {V : Type} [Space V] {G : Graph V} {P L W Q : V → Prop} {r prev i : Nat}
variable {u B : Rat} {v : Row} {k : V → Int} {l : V → Rat} {A H : V → V → Prop}
variable {F : V → V → Rat}

theorem lineOff {a o p t C : Rat}
    (p0 : 0 ≤ p) (p1 : p < 1) (e : o=p/(1-p))
    (low : t ≤ a*o) (high : t ≤ C-a) : t ≤ C*p := by
  have h : o*(1-p)=p := by rw [e,Rat.div_mul_cancel (by grind)]
  have g := congrArg (fun w => a*w) h
  have x := Rat.mul_le_mul_of_nonneg_right low (show 0 ≤ 1-p by grind)
  have y := Rat.mul_le_mul_of_nonneg_right high p0
  grind

def chargeDown (G : Graph V) (P : V → Prop) (A : V → V → Prop) (r : Nat) (i : V) :=
  max 0 (addedMass A (r:Rat)⁻¹ i - rowDef G P r i)

theorem Pressure.chargeSum (a : Pressure G P L W A H r prev i B u v k l F)
    (hr : 1760 ≤ r) (n : num V = (r:Int)*r+1) :
    let K := ((v.n+i:Nat):Int)
    let d := ((size W-K*(r:Int):Int):Rat)*(r:Rat)⁻¹
    max 0 (-d) ≤ rows L (chargeDown G P A r) := by
  intro K d
  have eqn := a.removed.toRemoved.delta n
  rw [a.stop.count] at eqn
  rw [show (r:Int)-((r:Int)-K) = K by omega] at eqn
  have rp : 0 < (r:Rat) := Rat.natCast_pos.mpr (by omega)
  have np := Rat.inv_pos.mpr rp
  have b : 0 ≤ rows L (chargeDown G P A r) := qNonneg fun j _ => (maxBoth 0 _).1
  have c : rows L (fun j => addedMass A (r:Rat)⁻¹ j-rowDef G P r j) ≤
      rows L (chargeDown G P A r) := qMono fun j _ => (maxBoth 0 _).2
  unfold addedMass rowDef at c
  simp only [Rat.div_def,qSub,qRight,qCast] at c
  have t : d = ((1:Rat)+(onS L (fun j => (r:Int)-size (sole G P j)):Rat)-
      (onS L (fun j => size (A j)):Rat))*(r:Rat)⁻¹ := by
    unfold d
    rw [eqn,Rat.intCast_sub,Rat.intCast_add,Rat.intCast_ofNat]
  change (if 0 ≤ -d then -d else 0) ≤ _
  split <;> grind

theorem PowerTwo {o p t h b a d u : Rat}
    (p0 : 0 ≤ p) (p1 : p < 1) (e : o=p/(1-p))
    (hb : -d ≤ h) (low : t+h ≤ a*o) (high : t+a ≤ 1+d-u)
    (cap : a ≤ b) : t ≤ min (b*o) ((1-u)*p) + d := by
  have y := lineOff p0 p1 e (show t-d ≤ a*o by grind)
    (show t-d ≤ 1-u-a by grind)
  have z : o*(1-p)=p := by rw [e,Rat.div_mul_cancel (by grind)]
  have v : 0 ≤ o := Rat.le_of_mul_le_mul_right (by grind) (show 0 < 1-p by grind)
  have f := Rat.mul_le_mul_of_nonneg_right cap v
  have k : t-d ≤ min (b*o) ((1-u)*p) := leMinCaps (by grind) y
  grind

theorem PowerOne {o p t h b a d u x : Rat}
    (p0 : 0 ≤ p) (p1 : p < 1) (e : o=p/(1-p))
    (low : t+h ≤ a*o) (high : t+a ≤ 1+d-u)
    (cap : a ≤ b) (dx : d+h ≤ x) :
    t ≤ min (b*o) ((1-u+x)*p) - h := by
  have y := lineOff p0 p1 e low (show t+h ≤ 1-u+x-a by grind)
  have z : o*(1-p)=p := by rw [e,Rat.div_mul_cancel (by grind)]
  have v : 0 ≤ o := Rat.le_of_mul_le_mul_right (by grind) (show 0 < 1-p by grind)
  have f := Rat.mul_le_mul_of_nonneg_right cap v
  have k : t+h ≤ min (b*o) ((1-u+x)*p) := leMinCaps (by grind) y
  grind

theorem Pressure.lossLines (a : Pressure G P L W A H r prev i B u v k l F)
    (hr : 1760 ≤ r) (n : num V = (r:Int)*r+1) (frame : Frame G P (r:Int))
    (o : Rat) (f : V → Rat)
    (one : ∀ j, L j → f j + chargeDown G P A r j ≤ rowDef G P r j * o)
    (two : ∀ j, L j → f j ≤ rowDemand G W r j) :
    let K := ((v.n+i:Nat):Int)
    let d := ((size W-K*(r:Int):Int):Rat)*(r:Rat)⁻¹
    let short := rows L (rowDef G P r)
    rows L f + max 0 (-d) ≤ short*o ∧ rows L f + short ≤ 1+d-u ∧
      short ≤ min B (1-u+tighterX v B u K) := by
  intro K d short
  have q := qMono one
  rw [qAdd,qRight] at q
  have p := qMono two
  have w := a.chargeSum hr n
  have c := countRows hr frame a.stop a.removed.toRemoved
  dsimp only at c w
  rw [qAdd] at c
  refine ⟨?_,?_,?_⟩
  · unfold short d K
    grind
  · unfold short d K
    grind
  · have u1 := a.prices.2.2.2.2
    rw [Rat.div_def,←qCast,←qRight] at u1
    unfold short rowDef
    simp only [Rat.div_def]
    exact u1

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Pressure.lossLines
