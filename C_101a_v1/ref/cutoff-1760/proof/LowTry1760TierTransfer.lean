/- Derived from TierTransfer.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760TierSchedules
noncomputable section
open Classical Private617
namespace FixGraph.Front.Inversion
open FixGraph.Front.Replacement
set_option maxHeartbeats 6100000
set_option maxRecDepth 60000

variable {V : Type} [Space V] {G : Graph V}
variable {P L H W O A D : V → Prop} {B : V → V → Prop}
variable {r : Int} {w : V → Rat} {R t u q : Rat} {x y : V}
variable {U e eta high Q land a j v : Rat}
variable {p f d ordinary special pair extra g Z : Rat}

theorem Charges.pairPass
    (b : Charges G P L H W O A D B r w x y R U e eta high Q land a t t 1 j j)
    (pt : 0 < t) (ht : t ≤ 1)
    (pw : 0 < p) (pf : 0 < f) (eq : j=min 1 (p/f))
    (pc : 0 ≤ special) (uc : special ≤ Z) (pg : 0 ≤ pair) (ug : pair ≤ g)
    (cost : p*ordinary+j*special+sq j*pair ≤ crossing G P L B w R)
    (test : pairTier U e eta high (size H:Rat) Q land a t j/p +
      Z*max 0 (1/f-1/p)+g*max 0 (d/sq f-sq j/p)+extra < d) :
    ordinary+(1/f)*special+(d/sq f)*pair+extra < d := by
  have h := specialPrice pw pf eq pc uc pg ug (Rat.le_trans cost (b.pair pt ht)) d
  grind

theorem Charges.soloPass
    (b : Charges G P L H W O A D B r w x y R U e eta high Q land a t u q j 0)
    (pv : 0 < v) (eqV : v+sq (1-u)+sq (1-q)=1)
    (pw : 0 < p) (pf : 0 < f) (eq : j=min 1 (p/f))
    (pc : 0 ≤ special) (uc : special ≤ Z)
    (cost : p*ordinary+j*special ≤ crossing G P L B w R)
    (test : soloTier U e eta high (size H:Rat) Q land a t u v j/p +
      Z*max 0 (1/f-1/p)+extra < d) :
    ordinary+(1/f)*special+extra < d := by
  have h := singlePrice pw pf eq pc uc (Rat.le_trans cost (b.solo pv eqV))
  grind

theorem Charges.sparsePass
    (b : Charges G P L H W O A D B r w x y R U e eta high Q land a t u q 0 0)
    (pv : 0 < v) (eqV : v+sq (1-u)+sq (1-q)=1)
    (pw : 0 < p) (cost : p*ordinary ≤ crossing G P L B w R)
    (test : soloTier U e eta high (size H:Rat) Q land a t u v 0/p + extra < d) :
    ordinary+extra < d := by
  let T := soloTier U e eta high (size H:Rat) Q land a t u v 0
  have h := Rat.le_trans cost (b.solo pv eqV)
  have k : ordinary ≤ T/p := by
    apply canR pw
    rw [Rat.div_mul_cancel (by grind)]
    unfold T
    grind
  unfold T at k
  grind

theorem Charges.ownPass
    (b : Charges G P L H W O A D B r w x y R U e eta high Q land a t t 1 j 0)
    (pt : 0 < t) (ht : t ≤ 1)
    (pw : 0 < p) (pf : 0 < f) (eq : j=min 1 (p/f))
    (pc : 0 ≤ special) (uc : special ≤ Z)
    (cost : p*ordinary+j*special ≤ crossing G P L B w R)
    (test : ownTier U e eta high (size H:Rat) Q land a t j/p +
      Z*max 0 (1/f-1/p) < d) :
    ordinary+(1/f)*special < d := by
  have h := singlePrice pw pf eq pc uc (Rat.le_trans cost (b.own pt ht))
  grind

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.Charges.pairPass
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.Charges.soloPass
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.Charges.ownPass
