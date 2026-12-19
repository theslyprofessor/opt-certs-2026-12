/- Derived from SingleList.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760ServeMass
import LowTry1760AssignedWidth
import LowTry1760WeightedRows

noncomputable section
open Classical
namespace FixGraph.Front.Extension
open Replacement Inversion
set_option maxHeartbeats 3700000

variable {V : Type} [Space V] {G : Graph V} {T W : V → Prop} {H : V → V → Prop}
variable {ρ σ e U d h D η z E : Rat} {s : V → Rat} {x i j k : V}

theorem poolTwo {f : V → Rat} (pos : ∀ i, T i → 0 ≤ f i)
    (a : T i) (b : T j) (ne : i ≠ j) :
    f i + f j ≤ rows T f := by
  have u := pointPool (T:=fun t => T t ∧ t≠j) (f:=f)
    (fun t p => pos t p.1) (i:=i) ⟨a,ne⟩
  rw [weightedDrop b]
  grind

theorem Served.oneWidth {Δ : Rat}
    (v : Served W s ρ Δ) (p : 0 ≤ ρ) (t : IsSplit W T H)
    (ti : T i) (G : Graph V) (x : V) :
    missed G (H i) ρ x - lossAt H s ρ i ≤ available G (fun v => v=x) H s ρ i := by
  have q := v.width p t ti G (fun v => v=x)
  rw [allowedOne] at q
  exact q

theorem Served.oneWindow
    (v : Served W s ρ (D-h)) (p : 0 ≤ ρ) (t : IsSplit W T H)
    (one : ∀ i, T i → z ≤ missed G (H i) ρ x)
    (two : ∀ i j, T i → T j → i ≠ j →
      z+E ≤ missed G (H i) ρ x + missed G (H j) ρ x) :
    let m := available G (fun v => v=x) H s ρ
    (∀ i, T i → z-D+h ≤ m i) ∧
      (∀ i j, T i → T j → i≠j → z-D+h+E ≤ m i+m j) := by
  intro m
  constructor
  · intro i ti
    have a := v.oneWidth p t ti G x
    have b := v.localLoss p t ti
    have c := one i ti
    unfold m
    grind
  intro i j ti tj ne
  have a := v.oneWidth p t ti G x
  have b := v.oneWidth p t tj G x
  have c := two i j ti tj ne
  have q := poolTwo (f:=lossAt H s ρ) (fun _ t' => v.part p t t') ti tj ne
  have u := v.subset p t (S:=T) (fun _ t' => t')
  unfold m
  grind

def baseWidth (σ e U h : Rat) := 1-((U+h)/(2*σ-e)+e)

theorem surplusAt {a : Rat} (pa : 0 < a)
    (ub : rows T (surplus G H ρ) ≤ U+h)
    (nn : ∀ i, T i → 0 ≤ surplus G H ρ i) (ti : T i) :
    surplus G H ρ i / a ≤ (U+h)/a := by
  have u := pointPool nn ti
  have v : surplus G H ρ i/a*a = surplus G H ρ i := Rat.div_mul_cancel (by grind)
  have w : (U+h)/a*a=U+h := Rat.div_mul_cancel (by grind)
  exact Rat.le_of_mul_le_mul_right (by grind) pa

theorem nearList (ep : 0 ≤ e) (pa : 0 < 2*σ-e)
    (ub : rows T (surplus G H ρ) ≤ U+h)
    (nn : ∀ i, T i → 0 ≤ surplus G H ρ i)
    (opt : LeastDebt G W T H) (p : 0 ≤ ρ)
    (tk : T k) (xk : H k x) (own : z=missed G (H k) ρ x)
    (other : ∀ i, T i → i≠k → 1-z-e/2-surplus G H ρ i/(2*σ-e) ≤ missed G (H i) ρ x)
    (ti : T i) (ne : i≠k) :
    max z (baseWidth σ e U h-z) ≤ missed G (H i) ρ x := by
  have l := surplusAt pa ub nn ti
  have r := stableMiss opt p tk ti xk
  have q := other i ti ne
  unfold baseWidth
  change (if z ≤ 1-((U+h)/(2*σ-e)+e)-z then 1-((U+h)/(2*σ-e)+e)-z else z) ≤ _
  split <;> grind

theorem nearMass (ep : 0 ≤ e) (pa : 0 < 2*σ-e)
    (ub : rows T (surplus G H ρ) ≤ U+h)
    (nn : ∀ i, T i → 0 ≤ surplus G H ρ i)
    (opt : LeastDebt G W T H) (p : 0 ≤ ρ)
    (tk : T k) (xk : H k x) (own : z=missed G (H k) ρ x)
    (other : ∀ i, T i → i≠k → 1-z-e/2-surplus G H ρ i/(2*σ-e) ≤ missed G (H i) ρ x)
    (served : Served W s ρ (D-h)) :
    let m := available G (fun v => v=x) H s ρ
    (∀ i, T i → z-D+h ≤ m i) ∧
      (∀ i j, T i → T j → i≠j → z-D+h+max z (baseWidth σ e U h-z) ≤ m i+m j) := by
  have a (i : V) (ti : T i) : z ≤ missed G (H i) ρ x := by
    rw [own]; exact stableMiss opt p tk ti xk
  apply served.oneWindow p opt.split a
  intro i j ti tj n
  by_cases l : i=k
  · have jn : j≠k := by grind
    have q := nearList ep pa ub nn opt p tk xk own other tj jn
    have r := a i ti
    grind
  have q := nearList ep pa ub nn opt p tk xk own other ti l
  have r := a j tj
  grind

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.nearMass
