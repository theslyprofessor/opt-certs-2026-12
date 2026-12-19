/- Derived from PlainOffers.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760FlatCharge
import LowTry1760SlotDirect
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

theorem ReadyOffers.uniform :
    ∀ l v, P l → mixedBlocks G P L B l v →
      rows T (fun i => 1*rawSlots G P L O W X B f ρ i v) ≤
        assignedRate L S M (fun _ => 1) 1 l*R := by
  simpa only [earned,ite_self] using
    z.weighted (v:=fun _ => 1) (j:=1) (fun _ _ => by grind) (by grind)

theorem ReadyOffers.minToll
    (h : Allocation G P L H W S B M r R U e eta high b a g Q cap total)
    (pd : 0 < d) (lo : ∀ i, T i → ¬S i → d ≤ m i)
    (bill : fullCross G P L S B M R ≤ C) :
    let N := rawMatrix G P L B (rawSlots G P L O W X B f ρ)
    let s := tollAt T N (specialAt S d m)
    let p := tollAt T N (pairAt S)
    (0 ≤ s ∧ s ≤ min C (twoTouch b high eta a e (size H:Rat) U g+2*g*Q)) ∧
      (0 ≤ p ∧ p ≤ g) := by
  intro N s p
  have l := z.flow h.basis.heavy
  obtain ⟨⟨ps,ss⟩,pp⟩ := h.basis.duoFlow l pd h.pair lo
  have j : ∀ i k, T i → T k → ¬S i → ¬S k → i≠k → d+0 ≤ m i+m k := by
    intro i k ti tk si sk _
    have li := lo i ti si
    have lk := lo k tk sk
    grind
  have pay : s+p ≤ C := by
    have price := (directOrigin pd lo j).cover (G:=G) l.positive z.uniform
    simp only [sq,Rat.one_mul,Rat.zero_mul,Rat.zero_add] at price
    exact Rat.le_trans price bill
  refine ⟨⟨ps,leMinCaps ?_ ss⟩,pp⟩
  have t : 0 ≤ p := pp.1
  grind

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.ReadyOffers.minToll
