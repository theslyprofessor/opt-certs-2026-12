/- Derived from FlowPair.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760FlowCorners
import LowTry1760Origins
noncomputable section
open Classical Private617
namespace FixGraph.Front.Inversion
open FixGraph.Front.Replacement
set_option maxHeartbeats 6600000
set_option maxRecDepth 60000

variable {V : Type} [Space V] {G : Graph V}
variable {P L H W O A D S T : V → Prop} {B : V → V → Prop}
variable {r : Int} {w m : V → Rat} {f : V → V → Rat} {R t : Rat} {x z : V}
variable {U e eta high Q land a j : Rat}
variable {E y d extra g Z : Rat}

def rawMatrix (G : Graph V) (P L : V → Prop) (B : V → V → Prop)
    (f : V → V → Rat) := flowCost G P (mixedBlocks G P L B) f

theorem pairPoint
    (b : Charges G P L H W O A D B r w x z R U e eta high Q land a t t 1 j j)
    (pd : 0 < d) (pf : 0 < y) (pt : 0 < t) (ut : t ≤ 1)
    (de : d ≤ E) (ok : d ≤ t*E) (jdef : j=min 1 ((t*E)/y))
    (short : ∀ i, T i → ¬S i → i=x → d ≤ m i)
    (long : ∀ i, T i → ¬S i → i≠x → E ≤ m i)
    (nn : ∀ i v, T i → 0 ≤ f i v)
    (col : ∀ l v, P l → mixedBlocks G P L B l v →
        rows T (fun i => slotRate S x j t i*f i v) ≤ w l*R)
    (special :
      let s:=tollAt T (rawMatrix G P L B f) (specialAt S d m)
      0 ≤ s ∧ s ≤ Z)
    (pair :
      let p:=tollAt T (rawMatrix G P L B f) (pairAt S)
      0 ≤ p ∧ p ≤ g)
    (test : pairTier U e eta high (size H:Rat) Q land a t j/(t*E) +
      Z*max 0 (1/y-1/(t*E))+g*max 0 (d/sq y-sq j/(t*E))+extra < d) :
    scaledTerms T S m d y (rawMatrix G P L B f)+extra < d := by
  have pw : 0 < t*E := by grind
  have pa := (specialMin pw pf jdef).1
  have h := shortService pd pa pt ut de ok short long
  exact b.pairPass pt ut pw pf jdef special.1 special.2 pair.1 pair.2
    (h.cover nn col) test

def pairMass (d E : Rat) (k i : V) := shortAt (fun _ => E) (fun _ => E-d) k i

omit [Space V] in
theorem pairLow (d E : Rat) (k i : V) (e : i=k) : pairMass d E k i=d := by
  unfold pairMass shortAt cornerMass atom
  rw [pos e.symm,Rat.intCast_ofNat,Rat.mul_one]
  grind

omit [Space V] in
theorem pairHigh (d E : Rat) (k i : V) (e : i≠k) : pairMass d E k i=E := by
  unfold pairMass shortAt cornerMass atom
  rw [neg (Ne.symm e),Rat.intCast_ofNat,Rat.mul_zero]
  grind

theorem pairCorners {N : V → V → Rat} {s : V → Rat} (hx : H x)
    (pd : 0 < d) (py : 0 < y)
    (orig : ∀ i, T i → ¬S i → H i)
    (nn : ∀ i j, T i → T j → 0 ≤ N i j)
    (ps : ∀ i, H i → 0 ≤ s i) (total : rows H s ≤ E-d)
    (up : ∀ i, H i → E-s i ≤ m i)
    (test : ∀ k, H k → scaledTerms T S (pairMass d E k) d y N + extra < d) :
    scaledTerms T S m d y N + extra < d := by
  obtain ⟨π,b⟩ := makeMixture hx pd ps total up
  have f : FixedPool H T S m π m (fun _ => E) (fun _ => E-d) d E := by
    refine ⟨b,orig,?_,?_,?_⟩
    · intro i _ _
      have := b.ord
      grind
    · intro i _ _; grind
    · intro i a u
      exact b.covers i (orig i a u)
  exact f.finish (Rat.le_of_lt pd) py nn test

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.pairPoint
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.pairCorners
