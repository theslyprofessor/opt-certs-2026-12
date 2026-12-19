/- Derived from SevenGraph.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760SevenEdge
import LowTry1760SevenCaps
import LowTry1760PlainOffers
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

variable {x y' : V} {present : Bool}

def ReadyOffers.seven (h : HasHeavy G P L W) (x y : V) :=
  summarySeven S T x y (rawMatrix G P L B (rawSlots G P L O W X B f ρ))
    (fun _ _ => flowNN (z.flow h).positive)

theorem ReadyOffers.sevenTier
    (h : Allocation G P L H W S B M r R U e eta high b a g Q cap total)
    (one : size S ≤ 1) (hx : H x) (hy : H y') (ne : x≠y')
    (t u q v j : Rat) (pt : 0 ≤ t) (lt : t ≤ 1) (pu : 0 ≤ u) (lu : u ≤ 1)
    (eq : t*q=u) (pv : 0 < v) (ev : v+sq (1-u)+sq (1-q)=1) (pj : 0 ≤ j) (lj : j ≤ 1) :
    (z.seven h.basis.heavy x y').weight t u j ≤
      soloTier U e eta high (size H:Rat) Q (min (a*Q) (cap*total)) a t u v j := by
  have vv (i : V) (_ : P i) : 0 ≤ sevenRate x y' t u i ∧ sevenRate x y' t u i ≤ 1 := by
    unfold sevenRate
    split
    · grind
    split <;> grind
  have pn (i : V) (_ : T i) : 0 ≤ myRates S x y' t u j i := by
    unfold myRates
    split
    · exact pj
    split
    · grind
    split <;> grind
  obtain ⟨A,D,p⟩ := h.reserve vv (t:=t) (u:=u) (q:=q) ⟨pj,lj⟩ (k:=0) Rat.le_refl (Or.inr one)
    hx hy ne (by rw [sevenRate,if_pos rfl])
    (by rw [sevenRate,if_neg (Ne.symm ne),if_pos rfl])
    (fun _ _ nx ny => by rw [sevenRate,if_neg nx,if_neg ny]) eq pt ⟨pu,lu⟩
  exact Rat.le_trans (edgeSeven (z.flow h.basis.heavy).positive pn
    (z.weighted vv ⟨pj,lj⟩)) (p.solo pv ev)

theorem ReadyOffers.sevenCaps
    (h : Allocation G P L H W S B M r R U e eta high b a g Q cap total)
    (one : size S ≤ 1) (hx : H x) (hy : H y') (ne : x≠y')
    (bill : fullCross G P L S B M R ≤ C)
    (lamp : oneTouch b high eta a e (size H:Rat) U+g*Q ≤ Z)
    (dark : present=false → ∀ i, ¬S i) :
    SevenCaps (z.seven h.basis.heavy x y') U e eta high (size H:Rat) Q
      (min (a*Q) (cap*total)) a C Z present := by
  have l := z.flow h.basis.heavy
  refine ⟨?_,?_,?_,z.sevenTier h one hx hy ne⟩
  · apply Rat.le_trans _ bill
    have unit : sevenRate x y' 1 1 = (fun _ => 1) := by
      funext i
      simp only [sevenRate,ite_self]
    have e := edgeSeven (x:=x) (y:=y') (t:=1) (u:=1) (j:=1) (M:=M) (P:=P)
      (G:=G) (B:=B) (L:=L) (S:=S) (R:=R) l.positive
      (fun _ _ => by simp only [myRates,ite_self]; grind)
      (by simpa only [myRates,unit,ite_self] using z.uniform)
    rw [unit] at e
    exact e
  · unfold ReadyOffers.seven
    rw [lampSum]
    exact Rat.le_trans (h.basis.soloFlow l (m:=fun _ => 1) (d:=1)
      (by grind) one (fun _ _ _ => Rat.le_refl)).1.2 lamp
  intro no
  unfold ReadyOffers.seven
  rw [lampSum]
  unfold rawMatrix
  rw [loneBill z.sub (flowCost G P (mixedBlocks G P L B) (rawSlots G P L O W X B f ρ))
    (fun _ _ => channelSym G P _ _ _),weightedZero (dark no)]

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.ReadyOffers.sevenCaps
