/- Derived from TouchOffer.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760TouchCount
import LowTry1760FlowLone
import LowTry1760FlowCouple
noncomputable section
open Classical Private617
namespace FixGraph.Front.Inversion
open FixGraph.Front.Replacement
set_option maxHeartbeats 6400000
set_option maxRecDepth 60000

variable {V : Type} [Space V] {G : Graph V}
variable {P L H W S T : V → Prop} {B : V → V → Prop}
variable {R U e eta x b a g Q d : Rat} {r : Int}
variable {M m : V → Rat} {f : V → V → Rat}

structure LightFlow (G : Graph V) (P L S T : V → Prop) (B : V → V → Prop)
    (f : V → V → Rat) (M : V → Rat) (R Q : Rat) : Prop where
  sub : ∀ i, S i → T i
  light : ∀ i, S i → L i
  positive : ∀ i y, T i → 0 ≤ f i y
  focus : ∀ i, S i → concentrated P (mixedBlocks G P L B) R i (f i)
  weights : ∀ i, L i → 0 ≤ M i
  total : rows L M ≤ Q
  col : ∀ l y, P l → mixedBlocks G P L B l y →
    columns T (ordinaryMask S) f y ≤ baseWeight L M l * R

variable (h : LightPrice G P L H W B r R U e eta x b a g)
variable (z : LightFlow G P L S T B f M R Q)
include h z

theorem LightPrice.offerAt {i : V} (si : S i) :
    channel G P (mixedBlocks G P L B) (f i) (columns T (ordinaryMask S) f) ≤
      touch G (sole G P i) W R + g*Q := by
  have li := z.light i si
  have ch : ∀ y, 0 ≤ columns T (ordinaryMask S) f y := by
    intro y
    apply qNonneg
    intro j hj
    apply Rat.mul_nonneg _ (z.positive j y hj)
    unfold ordinaryMask
    split <;> grind
  apply Rat.le_trans _ (laneSingle h.joint h.split li h.nonnegative z.weights z.total
    (fun _ lj ne => h.pair li lj ne))
  exact channelSingle (h.sub li) (fun y => z.positive i y (z.sub i si)) ch
    (z.focus i si) z.col

theorem LightPrice.soloFlow (pd : 0 < d) (sizeS : size S ≤ 1)
    (room : ∀ i, T i → ¬S i → d ≤ m i) :
    let N := flowCost G P (mixedBlocks G P L B) f
    let c := tollAt T N (specialAt S d m)
    (0 ≤ c ∧ c ≤ oneTouch b x eta a e (size H:Rat) U+g*Q) ∧
      tollAt T N (pairAt S)=0 := by
  intro N c
  have t := specialFlow G P (mixedBlocks G P L B) z.sub pd room z.positive
  have pq := Rat.le_trans (qNonneg z.weights) z.total
  exact ⟨⟨t.1,Rat.le_trans t.2 (h.atMostOne z.light sizeS pq
    (fun _ si => h.offerAt z si))⟩,noCouple sizeS T N⟩

theorem LightPrice.duoFlow (pd : 0 < d) (sizeS : size S ≤ 2)
    (room : ∀ i, T i → ¬S i → d ≤ m i) :
    let N := flowCost G P (mixedBlocks G P L B) f
    let c := tollAt T N (specialAt S d m)
    let p := tollAt T N (pairAt S)
    (0 ≤ c ∧ c ≤ twoTouch b x eta a e (size H:Rat) U g+2*g*Q) ∧
      (0 ≤ p ∧ p ≤ g) := by
  intro N c p
  have t := specialFlow G P (mixedBlocks G P L B) z.sub pd room z.positive
  have pq := Rat.le_trans (qNonneg z.weights) z.total
  refine ⟨⟨t.1,Rat.le_trans t.2 (h.atMostTwo z.light sizeS pq
    (fun _ si => h.offerAt z si))⟩,?_⟩
  refine coupleFlow z.sub sizeS h.nonnegative z.positive
    (fun i si => h.sub (z.light i si)) z.focus ?_
  intro i j si sj ne
  rw [laneLight (z.light i si) (z.light j sj) ne]
  exact h.pair (z.light i si) (z.light j sj) ne

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.LightPrice.soloFlow
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.LightPrice.duoFlow
