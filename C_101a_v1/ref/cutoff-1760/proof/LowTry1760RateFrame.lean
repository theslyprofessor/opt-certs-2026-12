/- Derived from RateFrame.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760RateGaps
import LowTry1760BandReturn
import LowTry1760GreedyDebt
noncomputable section
open Classical Private617
namespace FixGraph.Front.Replacement
open FixGraph.Front.Inversion
set_option maxHeartbeats 5700000
set_option maxRecDepth 60000

variable {V U : Type} [Space V] [Space U]
variable {G : Graph V} {P L W : V → Prop} {F : Graph (V × U)}
variable {A : V × U → Prop} {w : V → Rat} {r K : Int}
variable {ρ R e x eta M count width J β k b peak c : Rat}

/-- Physical data, before partitioning the possible b values and
before choosing full-degree pivots. The multiplier M is the L of star. -/
structure RateFrame (G : Graph V) (P L W : V → Prop) (r K : Int) (w : V → Rat)
    (F : Graph (V × U)) (ρ R e x eta M count width J β : Rat) : Prop where
  frame : Frame G P r
  tangent : Tangents G r
  order : 2 ≤ r
  space : K + size L ≤ r
  labels : 1 ≤ K
  price : subunion G P L W r w F
  copies : 0 < num U
  monoF : ∀ s t : V × U, G.adj s.1 t.1 → F.adj s t
  capped : cap F (fun z => W z.1) K
  weights : ∀ i, L i → 0 ≤ w i
  caps : ∀ i, L i → M*w i ≤ 1
  mult : 2 ≤ M
  pos : 0 < ρ
  mass : (num U:Rat)*ρ=R
  unit : (r:Rat)*R=1
  eps : 0 ≤ R ∧ R ≤ e
  tiny : 2*e ≤ 1
  plus : 0 ≤ eta
  window : -eta ≤ ((size W-K*r:Int):Rat)*R ∧ ((size W-K*r:Int):Rat)*R ≤ x
  land : 0 ≤ deficit G P L r w*R ∧ deficit G P L r w*R ≤ width/M
  total : 0 ≤ rows L w ∧ rows L w ≤ count/M
  pay2 : globalGap G F W r K 2 ρ ≤ J
  payM : globalGap G F W r K M ρ ≤ (M-1)*β

variable (g : RateFrame G P L W r K w F ρ R e x eta M count width J β)
include g

theorem RateFrame.tall : 2 ≤ r*num U := by
  have p := g.order
  have n := g.copies
  have t := Int.mul_le_mul_of_nonneg_left (show 1 ≤ num U by omega) (show 0 ≤ r by omega)
  omega

theorem RateFrame.costs :
    let b := binMass G F W ρ
    let δ := binLag F W r K ρ
    0 ≤ b ∧ 0 ≤ δ ∧ δ+2*b ≤ J ∧ δ+2*(M-1)*b ≤ (M-1)*β := by
  obtain ⟨a,c,d,u,_⟩ := binCosts g.capped g.monoF g.tall (by have := g.labels; omega)
    (by have := g.mult; grind) g.pay2 g.payM
  exact ⟨a,c,d,u⟩

theorem RateFrame.unitCopy : ((r*num U:Int):Rat)*ρ=1 := by
  rw [Rat.intCast_mul,Rat.mul_assoc,g.mass,g.unit]

theorem RateFrame.line (best : Best F (fun z => W z.1) A) (s : size A=K)
    (overLimit : (over F (fun z => W z.1) A:Rat)*ρ ≤ k*binLag F W r K ρ)
    (hb : binMass G F W ρ ≤ b)
    (upper : k*binLag F W r K ρ+eta+binMass G F W ρ/(1-e) ≤ peak)
    (capU : 1+binMass G F W ρ/(1-e) ≤ c) :
    LineGraph G P L W r w F A ρ R b peak (width/M) e (count/M) c := by
  have covers (i : V) (p : L i) : 1*w i ≤ 1 :=
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_right
      (show 1 ≤ M by have := g.mult; grind) (g.weights i p)) (g.caps i p)
  have q : size A+size L ≤ r := by rw [s]; exact g.space
  have b2 := doubleMass G F W ρ
  refine ⟨best,q,g.price,g.tangent,g.copies,g.monoF,covers,g.pos,g.mass,g.unit,
    g.eps,?_,g.land,g.total,?_⟩
  · rw [b2]
    grind
  · exact signedBounds g.frame g.copies (by have := g.order; omega) g.monoF best
      g.mass g.unit g.eps.2 (by have := g.tiny; grind) g.pos g.plus
      (by rw [s]; exact g.window.1) (by grind) capU

/-- The fallback J/2 uses an actual split of the copies. Both labels
and the original optimum can be fixed before invoking this estimate. -/
theorem RateFrame.greedy {T : V → Prop} {D : V → V → Prop}
    (orig : LeastDebt G W T D) (szT : size T=K) :
    (debtIn G T D:Rat)*R*R/2 ≤ J/2 := by
  let X := fun z : V × U => W z.1
  have restricted : cap F X (size T) := by rw [szT]; exact g.capped
  obtain ⟨C,s,p⟩ := greedyDebt restricted (r*num U)
  have nn : 0 ≤ deficitSq T C (r*num U) := by
    apply nonneg
    intro i
    apply Int.mul_nonneg (FixGraph.nn _)
    let z := r*num U - size (C i)
    change 0 ≤ z*z
    by_cases u : 0 ≤ z
    · exact Int.mul_nonneg u u
    · have := Int.mul_nonneg (show 0 ≤ -z by omega) (show 0 ≤ -z by omega)
      grind
  rw [szT] at p
  have before : debtIn F T C ≤ vol F X+K*(r*num U)*(r*num U)-2*(r*num U)*size X := by omega
  have pay := Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr before) (qSquare ρ)
  have charge : (debtIn F T C:Rat)*ρ*ρ ≤ 2*((1/2)*binLag F W r K ρ) := by
    rw [copyLagEq]
    unfold X at *
    grind
  have h := rawReturn orig rfl g.monoF s g.copies g.mass charge
  have a := g.costs.2.2.1
  grind

end FixGraph.Front.Replacement
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.RateFrame.line
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.RateFrame.greedy
