/- Derived from TierPrice.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760HeavyWeights
import LowTry1760LightWeights
noncomputable section
open Classical Private617
namespace FixGraph.Front.Replacement
open FixGraph.Front.Inversion
set_option maxHeartbeats 5000000
set_option maxRecDepth 60000

variable {V : Type} [Space V] {G : Graph V}
variable {P L H W O A D : V → Prop} {B : V → V → Prop}
variable {r : Int} {R t u q : Rat} {x y : V}

/-- W1 with two independently distinguished heavy rows and up to two
special light rows. Ordered crossing mass, with no unverified real bounds. -/
theorem tierPrice (frame : Frame G P r) (g : Tangents G r)
    (heavy : HasHeavy G P L W) (joint : ∀ i, I (P i)=I (H i)+I (L i))
    (split : IsSplit W H B) (unit : (r:Rat)*R=1) (pos : 0 ≤ R)
    (w : V → Rat) (weights : ∀ i, P i → 0 ≤ w i ∧ w i ≤ 1)
    (hx : H x) (hy : H y) (ne : x≠y) (wx : w x=1) (wy : w y=t)
    (other : ∀ i, H i → i≠x → i≠y → w i=u) (eqn : t*q=u)
    (lights : ∀ f:V→Rat, rows L f=rows O f+rows A f+rows D f)
    (oneA : size A ≤ 1) (oneD : size D ≤ 1) :
    let d:=((size W-size H*r:Int):Rat)*R
    let z₀:=slackRow B r R w x
    let z₁:=slackRow B r R w y
    let l:=rows O w
    let b:=deficit G P O r w*R
    let i:=rows A w
    let j:=rows D w
    let s:=deficit G P A r w*R
    let a:=deficit G P D r w*R
    edgeBill G P (mixedBlocks G P L B) w * R * R ≤ (debtIn G H B:Rat)*R*R +
      (sq (u*d-b-s-a+(1-u)*z₀+(1-q)*z₁)-sq z₀-sq z₁-sq s-sq a) +
      R*(sq (1+t+u*((size H:Rat)-2)+l+i+j) - (1+sq t+sq u*((size H:Rat)-2)) - sq i - sq j) := by
  intro d z₀ z₁ l b i j s a
  let z := slackRow (mixedBlocks G P L B) r R w
  have base := mixedUnion frame g heavy joint split unit w weights
  have piece (k : V) (p : H k) : z k = slackRow B r R w k := by
    unfold z slackRow gapAt
    rw [mixedBlocks,if_neg ((jointFacts joint k).2.1 p)]
  obtain ⟨mass,diag⟩ := weightTiers hx hy ne w wx wy other
  obtain ⟨low,delta⟩ := lightTotals G P r R w B lights oneA oneD
  have fullZ : rows P z = u*d-b-s-a+(1-u)*z₀+(1-q)*z₁ := by
    have upper := tierMass split r R w hx hy ne wx wy other eqn
    change rows H (slackRow B r R w) = u*d+(1-u)*z₀+(1-q)*z₁ at upper
    change rows L z = -b-s-a at low
    rw [weightedCut joint,qEq piece,upper,low]
    grind
  have diagZ : sq z₀+sq z₁+sq s+sq a ≤ rows P (fun k => sq (z k)) := by
    have upper := weightDiag hx hy ne z
    rw [piece x hx,piece y hy] at upper
    change sq z₀+sq z₁ ≤ rows H (fun k => sq (z k)) at upper
    change sq s+sq a ≤ rows L (fun k => sq (z k)) at delta
    rw [weightedCut joint]
    grind
  have fullW : rows P w = 1+t+u*((size H:Rat)-2)+l+i+j := by
    rw [weightedCut joint,mass,lights w]
    unfold l i j
    grind
  have diagW : 1+sq t+sq u*((size H:Rat)-2)+sq i+sq j ≤ rows P (fun k => sq (w k)) := by
    have ld := specialDiag lights oneA oneD w
    rw [weightedCut joint,diag]
    unfold i j
    grind
  have scale := Rat.mul_le_mul_of_nonneg_left diagW pos
  change edgeBill G P (mixedBlocks G P L B) w * R * R ≤ (debtIn G H B:Rat)*R*R +
      (sq (rows P z) - rows P (fun k => sq (z k))) +
      R * (sq (rows P w) - rows P (fun k => sq (w k))) at base
  rw [fullZ,fullW] at base
  exact Rat.le_trans base (by grind)

end FixGraph.Front.Replacement
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.tierPrice
