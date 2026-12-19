/- Derived from PaidGraph.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760UnionExcess
noncomputable section
open Classical Private617
namespace FixGraph.Front.Replacement
set_option maxHeartbeats 3600000
set_option maxRecDepth 60000

variable {V : Type} [Space V]
variable {G : Graph V} {P L W : V → Prop} {r k : Int}
variable {w : V → Rat}

/-- Freeze *one* graph at the actual total price. The same graph can
subsequently be used at many multipliers. -/
theorem pricedGraph (frame : Frame G P r) (bound : cap G (allV V) r)
    (subL : ∀ i, L i → P i) (heavy : HasHeavy G P L W)
    (low : ∀ i, L i → 0 ≤ w i)
    {R : Rat} (pr : 0 < R)
    (pay : ∀ i x, L i → W x → G.adj x i →
      (size (through G P W i x):Rat)/R ≤
      (size (misses G (sole G P i) x):Rat)/R * w i) :
    ∃ t, Legal G P L W t ∧ cap (augmented G (mark G L t)) W (r-size L) ∧
      2*(cost (mark G L t) W:Rat) ≤ totalPrice G P L W w := by
  obtain ⟨N,m,n,nm,lo,paid⟩ := payRational w low pr pay
  obtain ⟨σ,legal,prices⟩ := service subL (oneFromHeavy frame subL heavy) lo paid
  obtain ⟨t,ok,costCap,b⟩ := sample bound frame.free subL σ n legal
  have q := Rat.intCast_le_intCast.mpr (Int.le_trans b (scoreRowPrice subL legal lo prices))
  rw [priceCast nm] at q
  simp only [Rat.intCast_mul,Rat.intCast_ofNat] at q
  have p := Rat.intCast_pos.mpr n
  refine ⟨t,ok,costCap,canR p ?_⟩
  apply canR p
  grind

def budgeted (G : Graph V) (P L W : V → Prop) (w : V → Rat) (r : Int)
    (t : V → V) :=
  Legal G P L W t ∧ cap (augmented G (mark G L t)) W (r-size L) ∧
    2*(cost (mark G L t) W:Rat) ≤ totalPrice G P L W w

theorem simultaneous {t : V → V} (frame : Frame G P r)
    (tangent : Tangents G r) (subL : ∀ i, L i → P i)
    (heavy : HasHeavy G P L W) (low : ∀ i, L i → 0 ≤ w i)
    (ready : budgeted G P L W w r t)
    (hk : 2 ≤ k) (enough : k+size L ≤ r)
    {ρ e a : Rat} (unit : (r:Rat)*ρ=1) (nn : 0 ≤ ρ) (re : ρ ≤ e) (pa : 0 ≤ a)
    (narrow : ∀ i, L i → (bDef G P r i:Rat)*ρ ≤ a)
    {M Z : Rat} (large : 1 ≤ M)
    (capW : ∀ i, L i → M*w i ≤ 1)
    (sumw : M*rows L w ≤ Z) :
    let d := ((size W-k*r:Int):Rat)*ρ
    2*M*((cost (mark G L t) W:Rat)*ρ*ρ) - (beta G W r k:Rat)*ρ*ρ ≤
      max (sq d) (sq (d-a*Z)) + e*(sq ((k:Rat)+Z)-(k:Rat)) := by
  have c := unionEstimate frame tangent heavy subL hk enough unit nn re pa narrow
    large low capW sumw
  have h := Rat.mul_le_mul_of_nonneg_right ready.2.2
    (Rat.mul_nonneg (show 0 ≤ M by grind) (qSquare ρ))
  intro d
  have x : 2*M*((cost (mark G L t) W:Rat)*ρ*ρ) ≤
      M*(totalPrice G P L W w*ρ*ρ) := by grind
  apply Rat.le_trans _ c
  grind

end FixGraph.Front.Replacement
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.pricedGraph
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.simultaneous
