/- Derived from AssignedRows.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760SingleList
import LowTry1760DemandLedger

/-! For an assigned singleton every heavy index is external. One
    shared contact cap t pays for all heavy lists. The service loss
    on two distinct lists is bounded by D-h just once. -/
noncomputable section
open Classical Private617 FixGraph.Front.Inversion FixGraph.Front.Replacement
namespace FixGraph.Front.Extension
set_option maxHeartbeats 4600000
set_option maxRecDepth 64000

variable {V : Type} [Space V] {G : Graph V} {P L T W : V → Prop}
variable {A H : V → V → Prop} {v : Row} {l s : V → Rat} {F : V → V → Rat}
variable {ρ e U η h D t σ a b w k : Rat} {x i j : V}

def heavySpent (P L : V → Prop) (F : V → V → Rat) (x : V) :=
  rows (heavyLabels P L) (fun i => F i x)

theorem Ledger.spentCases (book : Ledger G P L W A H ρ e v l F) (x : V) :
    heavySpent P L F x = 0 ∨ v.s ≤ heavySpent P L F x := by
  by_cases q : ∃ i, heavyLabels P L i ∧ F i x ≠ 0
  · obtain ⟨i,ti,non⟩ := q
    have a := book.heavy i ti
    unfold heavyEarned at a
    dsimp only at a
    have hit : visits G (H i) (H i) ρ (v.s+heavyShift G H ρ e v.s i) x := by
      apply Classical.byContradiction
      intro miss
      exact non (a.off x miss)
    have floor := (a.floor hit).1
    exact Or.inr (Rat.le_trans floor (pointPool (T:=heavyLabels P L) (f:=fun j => F j x)
      (fun j h => book.nn j h.1 x) ti))
  left
  unfold heavySpent
  have zero (i : V) (ti : heavyLabels P L i) : F i x=0 := by
    apply Classical.byContradiction
    intro ne
    exact q ⟨i,ti,ne⟩
  rw [qEq (g:=fun _ => 0) zero,qConst,Rat.mul_zero]

theorem assignedSum (pp : e < 2*σ) (ps : 2*σ-e ≤ 1) (np : 0 ≤ e)
    (st : σ ≤ t) (hq : h ≤ η) (pn : 0 ≤ U+h)
    (price : a+b ≤ σ+t) (pair : w ≤ U+h)
    (line : 2-a-b-e-w/(2*σ-e) ≤ k+(D-h)) :
    lowPrice σ e η U D t + (baseWidth σ e U η-σ) ≤ k := by
  have low := (minCaps (min (1-σ-e-(U+η)/(2*σ-e)) (1-t-e-(U+η)/(2*t-e))+η)
    (1-t-e-U/(2*t-e))).1
  have first := (minCaps (1-σ-e-(U+η)/(2*σ-e)) (1-t-e-(U+η)/(2*t-e))).2
  have pt : 0 < 2*t-e := by grind
  have p : 0 < 2*σ-e := by grind
  have eq : (U+η)/(2*t-e)*(2*t-e) = U+η := Rat.div_mul_cancel (by grind)
  have pay : 0 ≤ (U+η)/(2*t-e) := canR pt (by grind)
  have m : (U+η)/(2*σ-e)*(2*σ-e) = U+η := Rat.div_mul_cancel (by grind)
  have n : w/(2*σ-e)*(2*σ-e) = w := Rat.div_mul_cancel (by grind)
  have diff := Rat.mul_nonneg (show 0 ≤ η-h by grind) (show 0 ≤ 1-(2*σ-e) by grind)
  have d : w/(2*σ-e)+η-h ≤ (U+η)/(2*σ-e) := canR p (by grind)
  unfold lowPrice baseWidth
  grind

theorem Ledger.assignedWindow (book : Ledger G P L W A H ρ e v l F)
    (split : IsSplit W (heavyLabels P L) H) (served : Served W s ρ (D-h))
    (pr : 0 ≤ ρ) (ep : ρ ≤ e) (pp : e < 2*v.s) (ps : 2*v.s-e ≤ 1)
    (hp : 0 ≤ h) (hq : h ≤ η)
    (nn : ∀ i, heavyLabels P L i → 0 ≤ surplus G H ρ i)
    (ub : rows (heavyLabels P L) (surplus G H ρ) ≤ U+h)
    (out : ∀ i, heavyLabels P L i → ¬H i x)
    (st : v.s ≤ t) (cap : heavySpent P L F x ≤ t) :
    let E := baseWidth v.s e U η-v.s
    let d := lowPrice v.s e η U D t
    let m := available G (fun y => y=x) H s ρ
    (∀ i, heavyLabels P L i → d ≤ m i) ∧
    (∀ i j, heavyLabels P L i → heavyLabels P L j → i≠j → d+E ≤ m i + m j) := by
  intro E d m
  let T := heavyLabels P L
  have a (i : V) (ti : T i) : 0 ≤ F i x := book.nn i ti.1 x
  have credit (i : V) (ti : T i) : F i x ≤ t :=
    Rat.le_trans (pointPool (f:=fun j => F j x) a ti) cap
  have p : 0 < 2*v.s-e := by grind
  have ne := Rat.le_trans pr ep
  constructor
  · intro i ti
    have b := book.heavy i ti
    unfold heavyEarned at b
    dsimp only at b
    have u := Rat.le_trans (pointPool nn ti) ub
    have w := outsideWidth pp ps st hp hq u (served.localLoss pr split ti) ep ne
      (γ:=heavyShift G H ρ e v.s i) rfl b.toEarned (out i ti) (credit i ti)
    exact Rat.le_trans w (served.oneWidth pr split ti G x)
  intro i j ti tj ij
  let c := fun i => max v.s (F i x)
  have price : c i+c j ≤ v.s+t := by
    have w := Rat.le_trans (poolTwo (f:=fun j => F j x) a ti tj ij) cap
    have x1 := credit i ti
    have x2 := credit j tj
    unfold c
    simp only [Rat.max_def]
    grind
  have short (i : V) (ti : T i) :
      1-c i-e/2-surplus G H ρ i/(2*v.s-e) ≤ missed G (H i) ρ x := by
    have b := book.heavy i ti
    unfold heavyEarned at b
    dsimp only at b
    exact heavySingle (γ:=heavyShift G H ρ e v.s i) rfl b.toEarned (out i ti)
      (maxBoth _ _).1 (maxBoth _ _).2
  have total := Rat.le_trans (poolTwo nn ti tj ij) ub
  have loss := Rat.le_trans (poolTwo (f:=lossAt H s ρ) (fun _ q => served.part pr split q)
    ti tj ij) (served.subset pr split (S:=T) (fun _ q => q))
  apply assignedSum pp ps ne st hq (Rat.le_trans (qNonneg nn) ub) price total
  have ai := short i ti
  have aj := short j tj
  have li := served.oneWidth pr split ti G x
  have lj := served.oneWidth pr split tj G x
  unfold m
  simp only [Rat.div_def] at ai aj ⊢
  grind

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Ledger.spentCases
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Ledger.assignedWindow
