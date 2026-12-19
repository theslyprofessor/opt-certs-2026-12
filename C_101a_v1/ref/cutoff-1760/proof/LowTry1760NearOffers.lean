/- Derived from NearOffers.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760SevenGraph
import LowTry1760SevenService
noncomputable section
open Classical Private617
namespace FixGraph.Front.Inversion
open FixGraph.Front.Replacement FixGraph.Front.Extension
set_option maxHeartbeats 6800000
set_option maxRecDepth 62000

variable {V I₀ : Type} [Space V] [Space I₀] {G : Graph V}
variable {P L H W S T O skip : V → Prop} {B : V → V → Prop}
variable {R U e eta high b a g Q cap total : Rat} {r : Int}
variable {M m s u : V → Rat} {f : V × I₀ → V} {μ ν : V → Int} {ρ : Rat}
variable {E F HD Δ y d C Z extra σ D h z : Rat} {x l : V} {present : Bool}
variable (o : ReadyOffers G P L S T O W (fun v => v=l) skip B μ ν f M ρ R Q)
variable (c : Allocation G P L H W S B M r R U e eta high b a g Q cap total)
variable (one : size S ≤ 1) (n : 2 ≤ size H) (hx : H x)
variable (bill : fullCross G P L S B M R ≤ C)
variable (lamp : oneTouch b high eta a e (size H:Rat) U+g*Q ≤ Z)
variable (dark : present=false → ∀ i, ¬S i)
variable (ord : ∀ i, T i → ¬S i → H i)
variable (own : z ≤ FixGraph.Front.Extension.missed G (B x) R l)
include o c one n hx bill lamp dark ord own

theorem ReadyOffers.windowPass
    (v : SevenRange z E F HD Δ d y)
    (service : Served W s R Δ) (pu : ∀ i, H i → 0 ≤ u i)
    (ub : rows H u ≤ F-E)
    (other : ∀ i, H i → i≠x → F-u i ≤ FixGraph.Front.Extension.missed G (B i) R l)
    (test : ∀ s, SevenCaps s U e eta high (size H:Rat) Q
      (min (a*Q) (cap*total)) a C Z present →
      s.cost E F (E-Δ) HD d y+extra < d) :
    scaledTerms T S (available G (fun v => v=l) B s R) d y
      (rawMatrix G P L B (rawSlots G P L O W (fun v => v=l) B f ρ)) + extra < d := by
  have w := listsAfter service c.basis.eps.1 c.basis.split hx ord pu ub own other
  exact w.guarantee v n one (fun _ _ => flowNN (o.flow c.basis.heavy).positive)
    (fun _ k ne => test _ (o.sevenCaps c one hx k ne bill lamp dark))

theorem ReadyOffers.nearOffers
    (service : Served W s R (D-h))
    (pa : 0 < 2*σ-e)
    (ub : rows H (FixGraph.Front.Extension.surplus G B R) ≤ U+h)
    (nn : ∀ i, H i → 0 ≤ FixGraph.Front.Extension.surplus G B R i)
    (other : ∀ i, H i → i≠x →
      1-z-e/2-FixGraph.Front.Extension.surplus G B R i/(2*σ-e) ≤ FixGraph.Front.Extension.missed G (B i) R l)
    (hn : 0 ≤ h) (hd : h ≤ D) (pd : 0 < z-D+h) (py : 0 < y)
    (ez : z ≤ baseWidth σ e U h-z)
    (ph : 0 < 1-z-e-D)
    (test : ∀ s, SevenCaps s U e eta high (size H:Rat) Q
      (min (a*Q) (cap*total)) a C Z present →
      let E := baseWidth σ e U h-z
      s.cost E (1-z-e) (E-z+(z-D+h)) (1-z-e-D) (z-D+h) y+extra < z-D+h) :
    scaledTerms T S (available G (fun v => v=l) B s R) (z-D+h) y
      (rawMatrix G P L B (rawSlots G P L O W (fun v => v=l) B f ρ)) + extra < z-D+h := by
  have pu (i : V) (hi : H i) : 0 ≤ FixGraph.Front.Extension.surplus G B R i/(2*σ-e) := by
    rw [Rat.div_def]
    exact Rat.mul_nonneg (nn i hi) (Rat.le_of_lt (Rat.inv_pos.mpr pa))
  have u := oneAngle (z:=z) pa ub
  have up := Rat.le_trans (qNonneg pu) u
  have v : SevenRange z (baseWidth σ e U h-z) (1-z-e) (1-z-e-D) (D-h) (z-D+h) y :=
    ⟨pd,py,by grind,by grind,ez,by grind,ph,by grind⟩
  apply o.windowPass c one n hx bill lamp dark ord own v service pu u
  · intro i hi ne
    have := other i hi ne
    have := Rat.le_trans c.basis.eps.1 c.basis.eps.2
    grind
  intro r hr
  rw [show baseWidth σ e U h-z-(D-h)=(baseWidth σ e U h-z)-z+(z-D+h) by grind]
  exact test r hr

theorem ReadyOffers.highWrapper
    (service : Served W s R (D-h))
    (other : ∀ i, H i → i≠x → z ≤ FixGraph.Front.Extension.missed G (B i) R l)
    (hn : 0 ≤ h) (hd : h ≤ D) (pd : 0 < z-D) (py : 0 < y)
    (test : ∀ s, SevenCaps s U e eta high (size H:Rat) Q
      (min (a*Q) (cap*total)) a C Z present →
      s.cost z z (z-D) (z-D) (z-D) y+extra < z-D) :
    scaledTerms T S (available G (fun v => v=l) B s R) (z-D) y
      (rawMatrix G P L B (rawSlots G P L O W (fun v => v=l) B f ρ)) + extra < z-D := by
  have v : SevenRange z z z (z-D) D (z-D) y :=
    ⟨pd,py,rfl,by grind,Rat.le_refl,Rat.le_refl,pd,Rat.le_refl⟩
  have serv : Served W s R D := ⟨service.bounds,Rat.le_trans service.cost (by grind)⟩
  refine o.windowPass c one n hx bill lamp dark ord own v serv
    (u:=fun _ => 0) (fun _ _ => Rat.le_refl) ?_ ?_ test
  · rw [qConst]; grind
  intro i hi ne
  have := other i hi ne
  grind

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.ReadyOffers.nearOffers
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.ReadyOffers.highWrapper
