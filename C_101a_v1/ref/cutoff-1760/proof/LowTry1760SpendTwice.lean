/- Derived from SpendTwice.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760Offers
import LowTry1760BasePrice
import LowTry1760RateStar
noncomputable section
open Classical Private617
namespace FixGraph.Front.Replacement
open FixGraph.Front.Inversion
set_option maxHeartbeats 9500000
set_option maxRecDepth 64000
variable {V : Type} [Space V]
variable {G : Graph V} {P L W : V → Prop} {C : V → V → Prop}
variable {r prev i : Nat} {u B : Rat} {v : Row}

theorem spendTwice (hr : 1760 ≤ r) (n : num V = (r:Int)*r+1)
    (frame : Frame G P (r:Int)) (bound : cap G (allV V) (r:Int))
    (tangent : Tangents G (r:Int))
    (st : Stop G P (r:Int) 1760 prev B v i u L)
    (cb : ∀ i, L i → rowDef G P r i ≤ v.a)
    (orig : actual G P L W r v)
    (small : (onS L (fun i => (r:Int)-size (sole G P i)):Rat)/(r:Rat) < B)
    (best : LeastDebt G W (heavyLabels P L) C)
    (excess : ((size W-((v.n+i:Nat):Int)*(r:Int):Int):Rat)*(r:Rat)⁻¹ ≤ v.x) :
    let K := ((v.n+i:Nat):Int)
    let R := (r:Rat)⁻¹
    let d := ((size W-K*(r:Int):Int):Rat)*R
    let x := tighterX v B u K
    let η := spreadCost v B u x
    let amt := refinePrice v v.mult (1/1760) u K x η (min B (1-u+x))
    (debtIn G (heavyLabels P L) C:Rat)*R*R/2 ≤ budget v B u K ∧
    d ≤ lastX v B u K ∧ (beta G W (r:Int) K:Rat)*R*R ≤ amt/(v.mult-1) := by
  intro K R d x η amt
  let e : Rat := 1/1760
  let bill := fun x M => refinePrice v M e u K x (spreadCost v B u x) (min B (1-u+x))
  let base := fun M => endpointBill v M e u K (spreadCost v B u v.x)
  let μ := (debtIn G (heavyLabels P L) C:Rat)*R*R/2
  have pm : 0 < v.mult-1 := by have := (rowEndpoints v st.row st.checked).1;grind
  have label : size (heavyLabels P L) = K := by
    rw [labelSize frame st.sub,st.count];unfold K;omega
  have unit : ((r:Int):Rat)*R=1 := by
    have rp : 0 < (r:Rat) := Rat.natCast_pos.mpr (by omega)
    rw [Rat.intCast_natCast]
    exact Rat.mul_inv_cancel _ (by grind)
  have inc (b : Rat) (p : μ ≤ b) : d ≤ b/(1-e) :=
    feedbackStep frame best.split label unit (invAt1760 hr) (by decide +kernel) p
  have g := bothOffers st.checked
  have main (M : Rat) : bill v.x M ≤ base M :=
    by
      have pick (a b c : Rat) : min (min a b) c ≤ b :=
        Rat.le_trans (minCaps _ _).1 (minCaps _ _).2
      exact pick _ _ _
  have pay1 : μ ≤ (firstOffer v B u K).2 := by
    have limit := main v.mult
    obtain ⟨N,w,F,ρ,pr⟩ := toFrame hr n frame bound tangent st cb orig small excess
      (base 2) (base v.mult/(v.mult-1)) (main 2)
      (by rw [ratioRestore pm];exact limit)
    exact pr.starPrice best label false v.roots g.1
  have hd : d ≤ x := leMinCaps excess (inc _ pay1)
  obtain ⟨N,w,F,ρ,pr⟩ := toFrame hr n frame bound tangent st cb orig small hd
    (bill x 2) (bill x v.mult/(v.mult-1)) Rat.le_refl
    (by rw [ratioRestore pm];exact Rat.le_refl)
  have pay2 : μ ≤ (nextOffer v B u K).2 := pr.starPrice best label true v.nextRoots g.2
  have comb : μ ≤ budget v B u K := leMinCaps pay1 pay2
  exact ⟨comb,leMinCaps hd (inc _ comb),pr.basePrice⟩

end FixGraph.Front.Replacement
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.spendTwice
