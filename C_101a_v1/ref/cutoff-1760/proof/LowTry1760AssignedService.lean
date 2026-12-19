/- Derived from AssignedService.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760AssignedRows
import LowTry1760AssignedPosting
import LowTry1760OneShare
import LowTry1760PriceReal

/-! Use the same loss and actual total heavy credit in the two-list
    estimate and in the ordinary spending bound. -/
noncomputable section
open Classical Private617 FixGraph.Front.Inversion FixGraph.Front.Replacement
namespace FixGraph.Front.Extension
set_option maxHeartbeats 5900000
set_option maxRecDepth 65000

variable {V : Type} [Space V] {G : Graph V} {P L W O : V → Prop}
variable {A H : V → V → Prop} {v : Row} {l s : V → Rat} {F : V → V → Rat}
variable {n i prev : Nat} {B u z : Rat} {k : V → Int} {x j : V}

theorem Pressure.assignedSpend (a : Pressure G P L W A H n prev i B u v k l F)
    (sub : ∀ i, O i → L i) (bad : collected P F x < z) :
    let w := heavySpent P L F x
    0 ≤ w ∧ w ≤ z ∧ rows O (fun i => rows (fun y => y=x) (F i)) ≤ z-w := by
  intro w
  have lft : rows (fun y => y=x) (collected P F) ≤ z := by
    rw [weightedOne]
    exact Rat.le_of_lt bad
  have b := a.ledger.remaining (O:=O) (S:=heavyLabels P L)
    (fun i t => a.stop.sub i (sub i t)) (fun _ t => t.1) (fun i t h => h.2 (sub i t)) lft
  have eq : rows (heavyLabels P L) (fun i => rows (fun y => y=x) (F i)) = w :=
    qEq (fun i _ => weightedOne x (F i))
  rw [eq] at b
  refine ⟨qNonneg (fun i t => a.ledger.nn i t.1 x),?_,b⟩
  exact Rat.le_trans (partOfPool (S:=heavyLabels P L) (T:=P) (f:=fun i => F i x)
    (fun i pi => a.ledger.nn i pi x) (fun _ p => p.1)) (Rat.le_of_lt bad)

theorem poolDiscount {R S δ h U : Rat} (pr : 0 ≤ R) (rn : R ≤ 1)
    (hp : 0 ≤ h) (bot : -δ ≤ h) (price : S ≤ U-(1-R)*δ) : S ≤ U+h := by
  have a := Rat.mul_nonneg (show 0 ≤ 1-R by grind) (show 0 ≤ δ+h by grind)
  have b := Rat.mul_nonneg pr hp
  grind

theorem Pressure.assignedEstimate (a : Pressure G P L W A H n prev i B u v k l F)
    (hr : 1760 ≤ n) (frame : Frame G P (n:Int))
    (lj : L j) (mem : lightPart G P A j x) :
    let K := ((v.n+i:Nat):Int)
    let ρ := (n:Rat)⁻¹
    let N := available G (fun y => y=x) H s ρ
    let d := assignedSize v B u K (heavySpent P L F x)
    let E := baseMass v B u K-v.s
    Served W s ρ (singleCost v B u K-max 0 (-widthDelta W n K)) →
      (∀ i, heavyLabels P L i → d ≤ N i) ∧
      (∀ i j, heavyLabels P L i → heavyLabels P L j → i≠j → d+E ≤ N i + N j) := by
  intro K ρ N d E served
  let h := max 0 (-widthDelta W n K)
  have pr : 0 ≤ ρ := Rat.le_of_lt (Rat.inv_pos.mpr
    (Rat.natCast_pos.mpr (show 0 < n by omega)))
  have ep : ρ ≤ 1/1760 := invAt1760 hr
  have g : LightGuard v (1/1760) := lightGuard a.stop.row
  have bound : 2*v.s-1/1760 ≤ 1 := by have t := g.top; grind
  have hp : 0 ≤ h := (maxBoth _ _).1
  have hq : h ≤ margin v B u K := by
    obtain ⟨_,pn,b,_⟩ := a.roomPos hr frame
    unfold h K
    rw [Rat.max_def]; split <;> grind
  have ub : rows (heavyLabels P L) (surplus G H ρ) ≤ Replacement.budget v B u K+h := by
    apply poolDiscount pr (by grind) hp (maxBoth 0 (-widthDelta W n K)).2
    exact a.balance.aggregate
  have own : primary G P L A H j x := by simpa [primary,lj] using mem
  have out (t : V) (ht : heavyLabels P L t) : ¬ H t x :=
    primaryAway a.parts (a.stop.sub j lj) ht (by rintro rfl; exact ht.2 lj) own
  exact a.ledger.assignedWindow a.opt.split served pr ep g.sigma bound hp hq
    a.balance.credit ub out (maxBoth v.s (heavySpent P L F x)).1 (maxBoth _ _).2

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Pressure.assignedSpend
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Pressure.assignedEstimate
