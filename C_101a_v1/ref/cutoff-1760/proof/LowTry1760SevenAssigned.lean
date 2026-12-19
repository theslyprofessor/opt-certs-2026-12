/- Derived from SevenAssigned.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760SevenLists
import LowTry1760SevenGraph
noncomputable section
open Classical Private617
namespace FixGraph.Front.Inversion
open FixGraph.Front.Replacement
set_option maxHeartbeats 6200000
set_option maxRecDepth 62000

variable {V I₀ : Type} [Space V] [Space I₀] {G : Graph V}
variable {P L H W S T X O skip : V → Prop} {B : V → V → Prop}
variable {R U e eta high b a g Q cap total : Rat} {r : Int}
variable {M m π : V → Rat} {f : V × I₀ → V} {μ ν : V → Int} {ρ : Rat}
variable {E y d C Z extra : Rat}
variable (z : ReadyOffers G P L S T O W X skip B μ ν f M ρ R Q)
include z

variable {x : V}

theorem ReadyOffers.assignedOffers
    (h : Allocation G P L H W S B M r R U e eta high b a g Q cap total)
    (one : size S ≤ 1) (n : 2 ≤ size H) (hx : H x)
    (bill : fullCross G P L S B M R ≤ C)
    (lamp : oneTouch b high eta a e (size H:Rat) U+g*Q ≤ Z)
    (pd : 0 < d) (de : d ≤ E) (py : 0 < y)
    (short : ∀ i, T i → ¬S i → i=x → d ≤ m i)
    (other : ∀ i, T i → ¬S i → i≠x → E ≤ m i)
    (test : ∀ s, SevenCaps s U e eta high (size H:Rat) Q
      (min (a*Q) (cap*total)) a C Z true →
      s.cost E E E E d y+extra < d) :
    scaledTerms T S m d y (rawMatrix G P L B (rawSlots G P L O W X B f ρ)) + extra < d := by
  obtain ⟨l,hl,ne⟩ := heavyOther n hx
  have result := test _ (z.sevenCaps h one hx hl ne bill lamp (by intro p; contradiction))
  have range : SevenRange d E E E 0 d y :=
    ⟨pd,py,by grind,Rat.le_refl,de,Rat.le_refl,by grind,by grind⟩
  have base : InitialLists T S x l m (fun _ => 0) d E E 0 := by
    refine ⟨fun _ _ => Rat.le_refl,fun _ _ => Rat.le_refl,fun _ _ _ _ _ => by grind,?_,?_,?_⟩
    · intro i ti si ix; have := short i ti si ix; grind
    · intro i ti si ix _; have := other i ti si ix; grind
    intro i ti si ix _; have := other i ti si ix; grind
  have h0 : scaledTerms T S m d y (rawMatrix G P L B (rawSlots G P L O W X B f ρ)) ≤
      (z.seven h.basis.heavy x l).cost E E E E d y := by
    have e := sevenBound (N:=rawMatrix G P L B (rawSlots G P L O W X B f ρ))
      range base one (fun _ _ => flowNN (z.flow h.basis.heavy).positive)
    rw [show E-0=E by grind] at e
    exact e
  exact (show ∀ a b t u : Rat, a ≤ b → b+t < u → a+t < u from
    fun _ _ _ _ p q => by grind) _ _ _ _ h0 result

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.ReadyOffers.assignedOffers
