/- Derived from SlotAllocation.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760SlotBudget
import LowTry1760SlotLabels
import LowTry1760LightRates
import LowTry1760TouchReal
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


def rowService (G : Graph V) (P W : V → Prop) (n : Nat) (v : Row)
    (j p : Rat) (l : V → Rat) :=
  serviceRates v (1/1760) j p l (rowDef G P n) (rowDemand G W n)

def serviceBudget (v : Row) (B u K j p : Rat) :=
  Qload (load v (1/1760) j p) (1+lastX v B u K-u) (room v B u K)

theorem Pressure.serviceCap (a : Pressure G P L W A H n prev i B u v k l F)
    (hr : 1760 ≤ n) (frame : Frame G P (n:Int))
    (arg : (j=1 ∧ p=v.p1) ∨ (j=2 ∧ p=v.p2)) :
    ∀ t, L t → ServiceCap v (1/1760) j p (l t) (rowService G P W n v j p l t) := by
  intro t lt
  have rp := Rat.inv_pos.mpr (Rat.natCast_pos.mpr (show 0 < n by omega))
  apply (markedRow a.stop.row arg).service (zeroGuards a.stop.row)
    (a.chargeUpper hr frame lt).1
  rw [rowDemand,Rat.div_def]
  exact Rat.mul_nonneg (Rat.intCast_nonneg.mpr (sz _)) (Rat.le_of_lt rp)

theorem Pressure.labelRows (a : Pressure G P L W A H n prev i B u v k l F)
    (frame : Frame G P (n:Int)) :
    size (heavyLabels P L) = ((v.n+i:Nat):Int) ∧ 2 ≤ size (heavyLabels P L) := by
  obtain ⟨_,_,_,_,nn,_⟩ := rowEndpoints v a.stop.row a.stop.checked
  rw [labelSize frame a.stop.sub,a.stop.count]
  omega

theorem Pressure.allocate (a : Pressure G P L W A H n prev i B u v k l F)
    (hr : 1760 ≤ n) (frame : Frame G P (n:Int)) (tg : Tangents G (n:Int))
    (arg : (j=1 ∧ p=v.p1) ∨ (j=2 ∧ p=v.p2))
    (small : size (specials G L Q X) ≤ 2) :
    let K := ((v.n+i:Nat):Int)
    let τ := load v (1/1760) j p
    let M := rowService G P W n v j p l
    Allocation G P L (heavyLabels P L) W (specials G L Q X) H M (n:Int) (n:Rat)⁻¹
      (Replacement.budget v B u K) (1/1760) (margin v B u K) (lastX v B u K)
      (touchBeta v B u K) v.a (sq v.a+1/1760) (serviceBudget v B u K j p)
      τ.cap (room v B u K) ∧
      rows L M ≤ τ.c*(1+spreadBy W (n:Int) (size (heavyLabels P L)) (n:Rat)⁻¹-u) := by
  intro K τ M
  have guard : ZeroGuards v (1/1760) := zeroGuards a.stop.row
  have g := markedRow a.stop.row arg
  have fee : rows L (rowDef G P n) ≤ room v B u K := by
    have t := a.prices.2.2.2.2
    rw [Rat.div_def,←qCast,←qRight] at t
    unfold rowDef
    simp only [Rat.div_def]
    exact t
  have pay := a.serviceCap hr frame arg
  have q := countRows hr frame a.stop a.removed.toRemoved
  have d : widthDelta W n K ≤ lastX v B u K := a.prices.2.1
  obtain ⟨c₁,c₂⟩ := serviceSum g guard d q
    (qNonneg fun t lt => (a.chargeUpper hr frame lt).1) fee l
  refine ⟨⟨a.lightPrice hr frame tg,fun _ s => s.1,small,?_,c₁,
    ⟨(g.positive guard).1,markedCapOne a.stop.row arg⟩,?_⟩,?_⟩
  · exact fun t lt => ⟨(pay t lt).nn,(pay t lt).abs⟩
  · unfold rowDef at fee
    simp only [Rat.div_def] at fee
    exact fee
  rw [(a.labelRows frame).1]
  exact c₂

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Pressure.serviceCap
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Pressure.allocate
