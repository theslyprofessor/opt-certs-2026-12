/- SPDX-License-Identifier: Apache-2.0
Adapted from Robert F. Tilley Jr., G-14, Inc., A uniform cutoff of 1,900 for the
Erdős–Gyárfás balanced-colouring conjecture, v1.0, DOI 10.5281/zenodo.25251931.
New rational plans and interval cover for the 1,760 proof.
-/
/- Derived from RankHighDeck.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Adapted for a third deficit above 36/1000 at r ≥ 1750. -/
import LowNewPlanFee

/-! Closed rational certificates and exact coverage. The largest deficit
    interval is open on its left. The next interval is also open there
    except at zero, where the zero deficit is retained. -/
namespace Private617.Rank
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def HighEnclosed (D Y Z : Rat) : Prop :=
  ∃ B p fees, completeCheck B p fees ∧
    B.E=572/1000000 ∧ B.ε=573/1000000 ∧
    B.a ≤ D ∧ D ≤ B.b ∧ B.x ≤ Y ∧ Y ≤ B.y ∧ Z ≤ B.h

def HighDeck (a b x y : Rat) : Prop :=
  ∀ D Y Z : Rat, 36/1000 < Z → Z ≤ Y → Y ≤ D → D+Y+Z ≤ 436/1000 →
    a < D → D ≤ b → (x=0 ∨ x < Y) → Y ≤ y → HighEnclosed D Y Z

def highOutside (a b x y : Rat) : Prop :=
  b ≤ a ∨ (x>b) ∨ 400/1000 ≤ a+x ∨ (0 < x ∧ y ≤ x)

instance (a b x y : Rat) : Decidable (highOutside a b x y) := by
  unfold highOutside; infer_instance

def highWraps (a b x y : Rat) (B : Box) : Prop :=
  B.E=572/1000000 ∧ B.ε=573/1000000 ∧
  B.a ≤ a ∧ b ≤ B.b ∧ B.x ≤ x ∧ y ≤ B.y ∧
  (y ≤ B.h ∨ 436/1000-a-x ≤ B.h)

instance (a b x y : Rat) (B : Box) : Decidable (highWraps a b x y B) := by
  unfold highWraps; infer_instance

def highClipOK (a b x y c z : Rat) : Prop :=
  (b ≤ c ∨ 400/1000-x ≤ c) ∧ (y ≤ z ∨ c ≤ z ∨ 400/1000-a ≤ z)

instance (a b x y c z : Rat) : Decidable (highClipOK a b x y c z) := by
  unfold highClipOK; infer_instance

variable {a b c x y z : Rat}

theorem HighDeck.empty (h : highOutside a b x y) : HighDeck a b x y := by
  intro D Y Z p l s t d u q w
  unfold highOutside at h
  grind

theorem HighDeck.leaf {B : Box} {p : Plan} {fees : Table Payment}
    (h : completeCheck B p fees) (k : highWraps a b x y B) : HighDeck a b x y := by
  intro D Y Z pZ l s t d u q w
  obtain ⟨e₁,e₂,lo,hi,left,right,hh⟩ := k
  refine ⟨B,p,fees,h,e₁,e₂,?_⟩
  grind

theorem HighDeck.clip (sub : HighDeck a c x z) (h : highClipOK a b x y c z) : HighDeck a b x y := by
  intro D Y Z p l s t d u q w
  unfold highClipOK at h
  have upper : D ≤ c := by grind
  exact sub D Y Z p l s t d upper q (by grind)

theorem HighDeck.joinD (left : HighDeck a c x y) (right : HighDeck c b x y) : HighDeck a b x y := by
  intro D Y Z p l s t d u q w
  by_cases f : D ≤ c
  · exact left D Y Z p l s t d f q w
  exact right D Y Z p l s t (by grind) u q w

theorem HighDeck.joinY (left : HighDeck a b x z) (right : HighDeck a b z y) : HighDeck a b x y := by
  intro D Y Z p l s t d u q w
  by_cases f : Y ≤ z
  · exact left D Y Z p l s t d u q f
  exact right D Y Z p l s t d u (Or.inr (by grind)) w

/- This one constant plan covers all small maxima. The negative
   failure cap prevents any need for a sender cost partition. -/
def highInitial : Box := ⟨0,1/10,0,1/10,1/10,572/1000000,573/1000000⟩
def highInitialPlan : Plan :=
  let lim : Limits := ⟨1/10,12/100,6/5,102/1000,0⟩
  let inp : Inbox := ⟨222/1000, -1/1000,⟨102/1000,102/1000,102/1000⟩⟩
  let nilCost : PriceList := ⟨0,0,0,0,0,0,[]⟩
  let table : Table PriceList := ⟨nilCost,nilCost,nilCost⟩
  ⟨⟨9/20,9/20,9/20,9/20,9/20⟩,⟨lim,lim,lim⟩,.direct inp table,inp,table,inp,table⟩
def highInitialPay : Table Payment := ⟨.simple (1/10),.simple (1/10),.simple (1/10)⟩

theorem highSmallPlan : completeCheck highInitial highInitialPlan highInitialPay := by decide +kernel

theorem HighDeck.cover (g : HighDeck (1/10) (364/1000) (36/1000) (200/1000)) {D Y Z : Rat}
    (p : 36/1000 < Z) (l : Z ≤ Y) (s : Y ≤ D) (t : D+Y+Z ≤ 436/1000) : HighEnclosed D Y Z := by
  by_cases h : D ≤ 1/10
  · refine ⟨highInitial,highInitialPlan,highInitialPay,highSmallPlan,rfl,rfl,?_⟩
    change 0 ≤ D ∧ D ≤ 1/10 ∧ 0 ≤ Y ∧ Y ≤ 1/10 ∧ Z ≤ 1/10
    grind
  exact g D Y Z p l s t (by grind) (by grind) (Or.inr (by grind)) (by grind)

end Private617.Rank
set_option pp.fullNames true in
#print axioms Private617.Rank.HighDeck.leaf
set_option pp.fullNames true in
#print axioms Private617.Rank.HighDeck.cover
