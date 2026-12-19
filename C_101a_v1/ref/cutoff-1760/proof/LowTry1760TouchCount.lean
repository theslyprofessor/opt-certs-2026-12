/- Derived from TouchCount.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760TouchReady
import LowTry1760LightWeights
noncomputable section
open Classical Private617
namespace FixGraph.Front.Inversion
open FixGraph.Front.Replacement
set_option maxHeartbeats 5200000
set_option maxRecDepth 60000

variable {V : Type} [Space V] {G : Graph V}
variable {P L H W S : V → Prop} {B : V → V → Prop}
variable {R U e eta x b a g Q : Rat} {r : Int} {f : V → Rat} {A D : Rat}

theorem oneOrZero (h : size S ≤ 1) (pa : 0 ≤ A) (u : ∀ i, S i → f i ≤ A) :
    rows S f ≤ A := by
  have hi := Rat.intCast_le_intCast.mpr h
  rw [Rat.intCast_ofNat] at hi
  have c := qMono u
  rw [qConst] at c
  have v := Rat.mul_le_mul_of_nonneg_right hi pa
  grind

theorem twoOrLess (h : size S ≤ 2) (pa : 0 ≤ A)
    (u : ∀ i, S i → f i ≤ A)
    (v : ∀ i j, S i → S j → i≠j → f i+f j ≤ A) :
    rows S f ≤ A := by
  by_cases haveS : ∃ i, S i
  · obtain ⟨i,si⟩ := haveS
    have n : size (fun j => S j ∧ j≠i) ≤ 1 := by
      have z := cutSize (dropPoint S i si)
      rw [show size (fun x => x=i)=1 from sing i] at z
      omega
    have s := oneOrZero n (show 0 ≤ A-f i by have := u i si; grind)
      (f:=f) (fun j hj => by have := v i j si hj.1 (Ne.symm hj.2); grind)
    rw [weightedDrop si]
    grind
  rw [weightedZero (A:=S) (fun i si => haveS ⟨i,si⟩)]
  exact pa

theorem touchOrder {K : Rat} (pk : 0 ≤ K) (pe : 0 ≤ e)
    (pg : 0 ≤ g) (pa : 0 ≤ a) (ph : 0 ≤ eta)
    (o : 0 ≤ oneTouch b x eta a e K U) :
    0 ≤ oneTouch b x eta a e K U ∧
      oneTouch b x eta a e K U ≤ twoTouch b x eta a e K U g := by
  have a₀ : 0 ≤ sq a := qSquare a
  have ap := Rat.mul_nonneg pa ph
  have ek := Rat.mul_nonneg pe pk
  have m : max (sq x) (sq eta+2*eta*a) ≤ max (sq x) (sq eta+4*eta*a+2*sq a) := by
    have t := maxBoth (sq x) (sq eta+4*eta*a+2*sq a)
    change (if sq x ≤ sq eta+2*eta*a then sq eta+2*eta*a else sq x) ≤ _
    split <;> grind
  have cap : touchOneCap b x eta a e K ≤ touchPairCap b x eta a e K := by
    apply canR (show (0:Rat)<2 by grind)
    rw [touchOneCap,touchPairCap,Rat.div_mul_cancel (by grind),Rat.div_mul_cancel (by grind)]
    grind
  unfold oneTouch at o
  unfold oneTouch twoTouch
  have n := minCaps (touchOneCap b x eta a e K) (U+e*(K+x)+a*eta)
  exact ⟨o,leMinCaps (Rat.le_trans n.1 cap) (by grind)⟩

variable (h : LightPrice G P L H W B r R U e eta x b a g)
include h

theorem LightPrice.order :
    0 ≤ oneTouch b x eta a e (size H:Rat) U ∧
      oneTouch b x eta a e (size H:Rat) U ≤ twoTouch b x eta a e (size H:Rat) U g := by
  have nl : 0 < size L := by
    have t := cutSize h.joint
    have k := h.frame.order
    have s := h.room
    omega
  obtain ⟨i,li⟩ := someP nl
  exact touchOrder (Rat.intCast_nonneg.mpr (sz H)) (Rat.le_trans h.eps.1 h.eps.2)
    h.nonnegative h.pa h.pg (Rat.le_trans (touchNN _ _ _ _) (h.one li))

theorem LightPrice.atMostOne (sl : ∀ i, S i → L i) (sizeS : size S ≤ 1) (pq : 0 ≤ Q)
    (point : ∀ i, S i → f i ≤ touch G (sole G P i) W R+g*Q) :
    rows S f ≤ oneTouch b x eta a e (size H:Rat) U+g*Q := by
  have q := Rat.mul_nonneg h.nonnegative pq
  have o := h.order.1
  apply oneOrZero sizeS (by grind)
  intro i si
  have := point i si
  have := h.one (sl i si)
  grind

theorem LightPrice.atMostTwo (sl : ∀ i, S i → L i) (sizeS : size S ≤ 2) (pq : 0 ≤ Q)
    (point : ∀ i, S i → f i ≤ touch G (sole G P i) W R+g*Q) :
    rows S f ≤ twoTouch b x eta a e (size H:Rat) U g+2*g*Q := by
  have q := Rat.mul_nonneg h.nonnegative pq
  have o := h.order
  apply twoOrLess sizeS (by grind)
  · intro i si
    have := point i si
    have := h.one (sl i si)
    grind
  intro i j si sj ne
  have u := h.two (sl i si) (sl j sj) ne
  have n := touchNN G (sole G P i) (sole G P j) R
  have := point i si
  have := point j sj
  grind

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.LightPrice.atMostOne
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.LightPrice.atMostTwo
