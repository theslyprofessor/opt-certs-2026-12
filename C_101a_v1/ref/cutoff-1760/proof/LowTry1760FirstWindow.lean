/- Derived from FirstWindow.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760FeeEnds
import LowTry1760MinimumWindow

noncomputable section
open Classical Private617
namespace FixGraph.Front.Inversion
open FixGraph.Front.Replacement
set_option maxHeartbeats 4200000
set_option maxRecDepth 60000
variable {V : Type} [Space V] {G : Graph V} {P L : V → Prop}

def endpointBill (v : Row) (M e u k η : Rat) :=
  let J := err v M e u k
  max (J v.x) (max (J (-η)) (J 0))

theorem pointBill {d e η : Rat} (v : Row) (M u k : Rat)
    (l : -η≤d) (h : d≤v.x) (p : 0≤e) :
    err v M e u k d ≤ endpointBill v M e u k η := by
  have t := feeEnds l h p v M u k
  let J := err v M e u k
  have m := maxBoth (J v.x) (max (J (-η)) (J 0))
  have n := (maxBoth (J (-η)) (J 0)).1
  apply Rat.le_trans t
  change (if J v.x ≤ J (-η) then J (-η) else J v.x) ≤ max (J v.x) (max (J (-η)) (J 0))
  split
  · exact Rat.le_trans n m.2
  · exact m.1

theorem firstWindow {r prev i : Nat} {u B : Rat} {v : Row}
    (hr : 1760 ≤ r) (n : num V = (r:Int)*r+1)
    (frame : Frame G P (r:Int)) (bound : cap G (allV V) (r:Int))
    (tangent : Tangents G (r:Int))
    (st : Stop G P (r:Int) 1760 prev B v i u L)
    (small : (onS L (fun i => (r:Int)-size (sole G P i)):Rat)/(r:Rat) < B)
    (cb : ∀ i, L i → rowDef G P r i ≤ v.a)
    (test : residualTest G r v i u) :
    let K := ((v.n+i:Nat):Int)
    let ρ := (r:Rat)⁻¹
    let p := 1/(1-v.w-v.p0)
    let a := min B (1-u+v.x)
    let η := min (a*(p-1)) ((1-u)*(1-1/p))
    let T := heavyLabels P L
    ∃ W H, actual G P L W r v ∧ LeastDebt G W T H ∧
      let d := ((size W-K*(r:Int):Int):Rat)*ρ
      d < v.x ∧ 1/(r:Rat)-η ≤ d ∧
      (onS L (fun i => (r:Int)-size (sole G P i)):Rat)/(r:Rat) ≤ a ∧
      (debtIn G T H:Rat)*ρ*ρ ≤ endpointBill v 2 (1/1760) u (K:Rat) η ∧
      (beta G W (r:Int) K:Rat)*ρ*ρ ≤ endpointBill v v.mult (1/1760) u (K:Rat) η / (v.mult-1) := by
  intro K ρ p a η T
  obtain ⟨W,act,high,total,low⟩ := window hr n frame bound tangent st small cb test
  obtain ⟨H,opt,price,extra⟩ := minimumWindow hr frame bound tangent st cb act
  refine ⟨W,H,act,opt,?_⟩
  intro d
  have h : d ≤ v.x := Rat.le_of_lt high
  have l : -η≤d := by
    have nn : 0 ≤ 1/(r:Rat) := by
      rw [Rat.div_def,Rat.one_mul]
      exact Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (by omega)))
    apply Rat.le_trans _ low
    change -η ≤ 1/(r:Rat)-η
    grind
  have e : 0 ≤ 1/(1760:Rat) := by grind
  refine ⟨high,low,total,Rat.le_trans price (pointBill v 2 u K l h e),?_⟩
  have t := Rat.le_trans extra (pointBill v v.mult u K l h e)
  have z : 0 < v.mult-1 := by have := (rowEndpoints v st.row st.checked).1; grind
  apply canR z
  rw [Rat.div_mul_cancel (show v.mult-1≠0 by grind),Rat.mul_comm _ (v.mult-1)]
  exact t

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.firstWindow
