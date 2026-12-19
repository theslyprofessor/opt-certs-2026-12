/- Derived from Residual.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760PickRow
import LowTry1760RowTest
noncomputable section
open Classical Private617
namespace FixGraph.Front
set_option maxHeartbeats 3200000
set_option maxRecDepth 60000
variable {V C : Type} [Space V] [Space C]

/-- Additional conditions on the actual residual graph needed in order
to apply the endpoint test. The theorem below does not construct it. -/
def residualTest (H : Graph V) (r : Nat) (v : Row) (i : Nat) (u : Rat) :=
  let k := ((v.n+i:Nat):Int)
  let ρ := (r:Rat)⁻¹
  ∀ (G : Graph V) (W : V → Prop) (D : V → V → Prop),
    (∀ x y, W x → W y → G.adj x y → H.adj x y) →
    cap (augmented G D) W k →
    let d := ((size W-k*(r:Int):Int):Rat)*ρ
    d ≤ 1 →
    2*v.mult*((cost D W:Rat)*ρ*ρ) - (beta G W r k:Rat)*ρ*ρ ≤
       err v v.mult (1/(1760:Rat)) u k d →
    d < v.x

def narrowed (G : Graph V) (P : V → Prop) (r : Nat) (s : List (List Row)) :=
  ∃ block v i u L prev A, block ∈ s ∧ v ∈ block ∧
    Stop G P r 1760 prev A v i u L ∧
    (onS L (fun x => (r:Int)-size (sole G P x)):Rat) / (r:Rat) < A ∧
    (∀ x, L x → (((r:Int)-size (sole G P x):Int):Rat)/(r:Rat) ≤ v.a) ∧
    residualTest G r v i u

theorem residual (c : V → V → C) (s : ∀ x y, c x y = c y x) (j : C) (r : Nat)
    (hr : 1760 ≤ r) (colors : num C = (r:Int)) (caps : ∀ i, cap (layer c s i) (allV V) (r:Int))
    {P : V → Prop} {plan : List (List Row)} (st : stoppedBlock (layer c s j) P r 1760 plan) :
    narrowed (layer c s j) P r plan := by
  obtain ⟨block,v,i,u,L,prev,A,q,z,h,t,b⟩ := st
  refine ⟨block,v,i,u,L,prev,A,q,z,h,t,b,?_⟩
  let k := ((v.n+i : Nat):Int)
  let ρ := (r:Rat)⁻¹
  intro G W D subG p d dm charge
  have pos : 0 < (r:Rat) := Rat.natCast_pos.mpr (by omega)
  have inv : 0 < ρ := Rat.inv_pos.mpr pos
  have unitR : ((r:Int):Rat)*ρ=1 := by
    rw [Rat.intCast_natCast]
    have e : (1:Rat)/(r:Rat)*(r:Rat)=1 := Rat.div_mul_cancel (by grind)
    rw [Rat.div_def,Rat.one_mul,Rat.mul_comm] at e
    exact e
  have le : ρ ≤ 1/((1760:Nat):Rat) := by
    have low : (↑(1760:Nat):Rat) ≤ (r:Rat) := Rat.natCast_le_natCast.mpr hr
    have s1 := Rat.mul_le_mul_of_nonneg_right low (Rat.le_of_lt inv)
    rw [Rat.intCast_natCast] at unitR
    apply Classical.byContradiction;intro no
    have x : 1/((1760:Nat):Rat)<ρ := by grind
    rw [Rat.div_lt_iff (by decide : (0:Rat)<(↑(1760:Nat):Rat))] at x
    grind
  exact rowRule c s j W D (by omega) colors caps subG v (by decide) h.row h.checked
    (k:=k) rfl p unitR (Rat.le_of_lt inv) le (d:=d) rfl dm charge
end FixGraph.Front
set_option pp.fullNames true in
#print axioms FixGraph.Front.residual
