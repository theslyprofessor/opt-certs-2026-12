/- Derived from OfferEdges.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760OfferCharge
noncomputable section
open Classical
namespace FixGraph.Front.Replacement
open FixGraph.Front.Inversion
set_option maxHeartbeats 4500000
set_option maxRecDepth 60000

variable {V J Y : Type} [Space V] [Space J] [Space Y]
variable {G : Graph V} {P A Q : V → Prop} {B : V → V → Prop}
variable {T : J → Prop} {p : J → Y → Rat} {O : J → Y → V → Prop}
variable {r : Int}

omit [Space V] [Space J] in
theorem offerMeanNN {i : J} (law : BundleLaw (p i)) (x : V) :
    0 ≤ offerMean O p i x :=
  qNonneg fun a _ => Rat.mul_nonneg (law.nn a) (Rat.intCast_nonneg.mpr (nn _))

theorem hazardNN {f : V → Rat} (pf : ∀ x, 0 ≤ f x) :
    0 ≤ hazard G A f :=
  qNonneg fun x _ => Rat.mul_nonneg (pf x) (Rat.intCast_nonneg.mpr (nn _))

theorem channelNN {f g : V → Rat} (pf : ∀ x, 0 ≤ f x) (pg : ∀ y, 0 ≤ g y) :
    0 ≤ channel G P B f g := by
  unfold channel
  apply qNonneg
  intro i _
  apply qNonneg
  intro j _
  split
  · exact Rat.le_refl
  · exact qNonneg fun x _ => qNonneg fun y _ =>
      Rat.mul_nonneg (Rat.mul_nonneg (pf x) (pg y)) (Rat.intCast_nonneg.mpr (nn _))

omit [Space V] [Space J] [Space Y] in
theorem offeredNN (O : J → Y → V → Prop) (i : J) (a : Y) (x : V) :
    0 ≤ offered O i a x := Rat.intCast_nonneg.mpr (nn _)

omit [Space J] [Space Y] in
theorem offerChargeNN (G : Graph V) (P A : V → Prop) (B : V → V → Prop)
    (O : J → Y → V → Prop) (i j : J) (a b : Y) :
    0 ≤ offerCharge G P A B O i j a b := by
  unfold offerCharge
  split
  · exact Rat.mul_nonneg (by grind) (hazardNN (offeredNN O i a))
  · exact channelNN (offeredNN O i a) (offeredNN O j b)

omit [Space J] [Space Y] in
theorem dangerCost {i : J} {a : Y} {x y : V}
    (ox : O i a x) (ay : A y) (adj : G.adj x y) :
    1 ≤ hazard G A (offered O i a) := by
  let f := fun z => offered O i a z*(I (∃ b, A b ∧ G.adj z b):Rat)
  have e : f x = 1 := by
    unfold f
    rw [offered,pos ox,pos (show ∃ b, A b ∧ G.adj x b from ⟨y,ay,adj⟩),
      Rat.intCast_ofNat,Rat.one_mul]
  rw [←e]
  exact rowAtom (i:=x) (H:=allV V) (f:=f) trivial fun z _ =>
    Rat.mul_nonneg (offeredNN O i a z) (Rat.intCast_nonneg.mpr (nn _))

omit [Space J] [Space Y] in
theorem crossingCost {i j : J} {a b : Y} {l h x y : V}
    (pl : P l) (ph : P h) (ne : l≠h) (bl : B l x) (bh : B h y)
    (ox : O i a x) (oy : O j b y) (adj : G.adj x y) :
    1 ≤ channel G P B (offered O i a) (offered O j b) := by
  let C := fun x y => offered O i a x * offered O j b y * (I (G.adj x y):Rat)
  let D := fun x h => rows (B h) (C x)
  let E := fun l h => if l=h then 0 else rows (B l) (fun x => D x h)
  have posC (x y : V) : 0 ≤ C x y :=
    Rat.mul_nonneg (Rat.mul_nonneg (offeredNN O i a x) (offeredNN O j b y))
      (Rat.intCast_nonneg.mpr (nn _))
  have posD (x h : V) : 0 ≤ D x h := qNonneg fun y _ => posC x y
  have posE (l h : V) : 0 ≤ E l h := by
    unfold E
    split
    · exact Rat.le_refl
    · exact qNonneg fun x _ => posD x h
  have a₁ : C x y ≤ D x h := rowAtom (f:=C x) bh fun y _ => posC x y
  have a₂ : D x h ≤ E l h := by
    rw [show E l h=rows (B l) (fun z => D z h) from if_neg ne]
    exact rowAtom (f:=fun z => D z h) bl fun z _ => posD z h
  have a₃ : E l h ≤ rows P (E l) := rowAtom ph fun z _ => posE l z
  have a₄ : rows P (E l) ≤ channel G P B (offered O i a) (offered O j b) :=
    rowAtom (f:=fun z => rows P (E z)) pl fun z _ => qNonneg fun k _ => posE z k
  have e : C x y = 1 := by
    unfold C
    rw [offered,offered,pos ox,pos oy,pos adj,Rat.intCast_ofNat,Rat.one_mul,Rat.one_mul]
  exact Rat.le_trans (show 1 ≤ C x y by rw [e];exact Rat.le_refl)
    (Rat.le_trans a₁ (Rat.le_trans a₂ (Rat.le_trans a₃ a₄)))

end FixGraph.Front.Replacement
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.crossingCost
