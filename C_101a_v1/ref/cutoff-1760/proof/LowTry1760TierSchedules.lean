/- Derived from TierSchedules.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760TierCost
import LowTry1760TierProducts
noncomputable section
open Classical Private617
namespace FixGraph.Front.Inversion
open FixGraph.Front.Replacement
set_option maxHeartbeats 6100000
set_option maxRecDepth 60000

variable {V : Type} [Space V] {G : Graph V}
variable {P L H W O A D : V → Prop} {B : V → V → Prop}
variable {r : Int} {w : V → Rat} {R t u q : Rat} {x y : V}
variable {U e eta high Q land a j k v : Rat}

def pairTier (U e eta high K Q land a t j : Rat) :=
  let v := t*(2-t)
  let quad := max (sq (t*high)/v) (sq (t*eta+land+2*j*a)/v-2*sq (j*a))
  let cb := sq (1+t*(K-1)+2*j+Q)-1-sq t*(K-1)-2*sq j
  U+(quad+e*cb)/2

def soloTier (U e eta high K Q land a t u v j : Rat) :=
  let quad := max (sq (u*high)/v) (sq (u*eta+land+j*a)/v-sq (j*a))
  let cb := sq (1+t+u*(K-2)+j+Q)-1-sq t-sq u*(K-2)-sq j
  U+(quad+e*cb)/2

def ownTier (U e eta high K Q land a t j : Rat) :=
  let v := t*(2-t)
  let quad := max (sq (t*high)/v) (sq (t*eta+land+j*a)/v-sq (j*a))
  let cb := sq (1+t*(K-1)+j+Q)-1-sq t*(K-1)-sq j
  U+(quad+e*cb)/2

theorem Charges.pair
    (b : Charges G P L H W O A D B r w x y R U e eta high Q land a t t 1 j j)
    (pt : 0 < t) (ht : t ≤ 1) :
    crossing G P L B w R ≤ pairTier U e eta high (size H:Rat) Q land a t j := by
  have h := b.bound (Rat.mul_pos pt (show 0 < 2-t by grind)) (by unfold sq; grind)
  have eq : tierBill U e eta high (size H:Rat) Q land a t t (t*(2-t)) j j =
      pairTier U e eta high (size H:Rat) Q land a t j := by
    dsimp only [tierBill,pairTier]
    rw [show t*eta+land+j*a+j*a=t*eta+land+2*j*a by grind,
        show 1+t+t*((size H:Rat)-2)+Q+j+j=1+t*((size H:Rat)-1)+2*j+Q by grind]
    have eq₀ (x y : Rat) : x-y-y=x-2*y := by grind
    rw [eq₀ _ (sq (j*a))]
    grind
  rw [←eq]
  exact h

theorem Charges.solo
    (b : Charges G P L H W O A D B r w x y R U e eta high Q land a t u q j 0)
    (pv : 0 < v) (eq : v+sq (1-u)+sq (1-q)=1) :
    crossing G P L B w R ≤ soloTier U e eta high (size H:Rat) Q land a t u v j := by
  have h := b.bound pv eq
  have same : tierBill U e eta high (size H:Rat) Q land a t u v j 0 =
      soloTier U e eta high (size H:Rat) Q land a t u v j := by
    dsimp only [tierBill,soloTier]
    simp only [Rat.zero_mul,Rat.add_zero,show sq 0=0 by unfold sq; grind,show ∀ c : Rat, c-0=c by intro c; grind]
    rw [show 1+t+u*((size H:Rat)-2)+Q+j=1+t+u*((size H:Rat)-2)+j+Q by grind]
    grind
  rw [←same]
  exact h

theorem Charges.own
    (b : Charges G P L H W O A D B r w x y R U e eta high Q land a t t 1 j 0)
    (pt : 0 < t) (ht : t ≤ 1) :
    crossing G P L B w R ≤ ownTier U e eta high (size H:Rat) Q land a t j := by
  have h := b.solo (Rat.mul_pos pt (show 0 < 2-t by grind)) (by unfold sq; grind)
  have same : soloTier U e eta high (size H:Rat) Q land a t t (t*(2-t)) j =
      ownTier U e eta high (size H:Rat) Q land a t j := by
    dsimp only [soloTier,ownTier]
    rw [show 1+t+t*((size H:Rat)-2)+j+Q=1+t*((size H:Rat)-1)+j+Q by grind]
    grind
  rw [←same]
  exact h

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.Charges.pair
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.Charges.solo
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.Charges.own
