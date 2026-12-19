/- Derived from TierCost.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760TierPrice
import LowTry1760SpecialCount
noncomputable section
open Classical Private617
namespace FixGraph.Front.Inversion
open FixGraph.Front.Replacement
set_option maxHeartbeats 7100000
set_option maxRecDepth 60000

variable {V : Type} [Space V] {G : Graph V}
variable {P L H W O A D : V → Prop} {B : V → V → Prop}
variable {r : Int} {w : V → Rat} {R t u q : Rat} {x y : V}
variable {U e eta high Q land a j k v : Rat}

def tierBill (U e eta high K Q land a t u v j k : Rat) :=
  U + (max (sq (u*high)/v)
    (sq (u*eta+land+j*a+k*a)/v-sq (j*a)-sq (k*a)) +
    e*(sq (1+t+u*(K-2)+Q+j+k)-(1+sq t+sq u*(K-2))-sq j-sq k))/2

def crossing (G : Graph V) (P L : V → Prop) (B : V → V → Prop) (w : V → Rat) (R : Rat) :=
  edgeBill G P (mixedBlocks G P L B) w*R*R/2

structure Charges (G : Graph V) (P L H W O A D : V → Prop) (B : V → V → Prop)
    (r : Int) (w : V → Rat) (x y : V)
    (R U e eta high Q land a t u q j k : Rat) : Prop where
  frame : Frame G P r
  tangents : Tangents G r
  heavy : HasHeavy G P L W
  joint : ∀ i, I (P i)=I (H i)+I (L i)
  split : IsSplit W H B
  unit : (r:Rat)*R=1
  eps : 0 ≤ R ∧ R ≤ e
  count : 2 ≤ (size H:Rat)
  debt : (debtIn G H B:Rat)*R*R ≤ 2*U
  weights : ∀ i, P i → 0 ≤ w i ∧ w i ≤ 1
  first : H x
  second : H y
  ne : x ≠ y
  wx : w x=1
  wy : w y=t
  other : ∀ i, H i → i≠x → i≠y → w i=u
  eqn : t*q=u
  lower : 0 ≤ t
  thin : 0 ≤ u ∧ u ≤ 1
  lights : ∀ f:V→Rat, rows L f=rows O f+rows A f+rows D f
  oneA : size A ≤ 1
  oneD : size D ≤ 1
  pe : 0 ≤ eta
  gap : let d:=((size W-size H*r:Int):Rat)*R
        (-eta) ≤ d ∧ d ≤ high
  ordinary : 0 ≤ rows O w ∧ rows O w ≤ Q
  massA : 0 ≤ rows A w ∧ rows A w ≤ j
  massD : 0 ≤ rows D w ∧ rows D w ≤ k
  landO : 0 ≤ deficit G P O r w*R ∧ deficit G P O r w*R ≤ land
  landA : 0 ≤ deficit G P A r w*R ∧ deficit G P A r w*R ≤ j*a
  landD : 0 ≤ deficit G P D r w*R ∧ deficit G P D r w*R ≤ k*a

theorem Charges.bound (b : Charges G P L H W O A D B r w x y R U e eta high Q land a t u q j k)
    (pv : 0 < v) (eq : v+sq (1-u)+sq (1-q)=1) :
    crossing G P L B w R ≤ tierBill U e eta high (size H:Rat) Q land a t u v j k := by
  have g := tierPrice b.frame b.tangents b.heavy b.joint b.split b.unit b.eps.1 w
    b.weights b.first b.second b.ne b.wx b.wy b.other b.eqn b.lights b.oneA b.oneD
  obtain ⟨n,l⟩ := heavyDiag b.lower b.thin.1 b.thin.2 b.count
  unfold tierBill
  apply specialCost (y:=slackRow B r R w x) (z:=slackRow B r R w y)
    pv eq b.thin.1 b.gap.1 b.gap.2 b.pe b.landO.1 b.landO.2
    b.landA.1 b.landA.2 b.landD.1 b.landD.2 b.eps.1 b.eps.2 n l
    b.ordinary.1 b.ordinary.2 b.massA.1 b.massA.2 b.massD.1 b.massD.2
  have half (a : Rat) : 2*(a/2)=a := by rw [Rat.mul_comm,Rat.div_mul_cancel (by grind)]
  unfold crossing
  rw [half]
  have h := b.debt
  exact Rat.le_trans g (by grind)

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.Charges.bound
