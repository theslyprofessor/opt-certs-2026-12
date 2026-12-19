/- Derived from RankDeck.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Adapted imports and estimates for the three-row argument in the 1,760 proof. -/
import LowNewPlanFee

/-! Closed rational certificates and exact coverage. The largest deficit
    interval is open on its left. The next interval is also open there
    except at zero, where the zero deficit is retained. -/
namespace Private617.Rank
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def Enclosed (D Y Z : Rat) : Prop :=
  ∃ B p fees, completeCheck B p fees ∧
    B.E=572/1000000 ∧ B.ε=573/1000000 ∧
    B.a ≤ D ∧ D ≤ B.b ∧ B.x ≤ Y ∧ Y ≤ B.y ∧ Z ≤ B.h

def Deck (a b x y : Rat) : Prop :=
  ∀ D Y Z : Rat, 0 ≤ Z → Z ≤ Y → Y ≤ D → D+Y+Z ≤ 417/1000 →
    a < D → D ≤ b → (x=0 ∨ x < Y) → Y ≤ y → Enclosed D Y Z

def outside (a b x y : Rat) : Prop :=
  b ≤ a ∨ (x>b) ∨ 417/1000 ≤ a+x ∨ (0 < x ∧ y ≤ x)

instance (a b x y : Rat) : Decidable (outside a b x y) := by
  unfold outside; infer_instance

def wraps (a b x y : Rat) (B : Box) : Prop :=
  B.E=572/1000000 ∧ B.ε=573/1000000 ∧
  B.a ≤ a ∧ b ≤ B.b ∧ B.x ≤ x ∧ y ≤ B.y ∧
  (y ≤ B.h ∨ 417/1000-a-x ≤ B.h)

instance (a b x y : Rat) (B : Box) : Decidable (wraps a b x y B) := by
  unfold wraps; infer_instance

def clipOK (a b x y c z : Rat) : Prop :=
  (b ≤ c ∨ 417/1000-x ≤ c) ∧ (y ≤ z ∨ c ≤ z ∨ 417/1000-a ≤ z)

instance (a b x y c z : Rat) : Decidable (clipOK a b x y c z) := by
  unfold clipOK; infer_instance

variable {a b c x y z : Rat}

theorem Deck.empty (h : outside a b x y) : Deck a b x y := by
  intro D Y Z p l s t d u q w
  unfold outside at h
  grind

theorem Deck.leaf {B : Box} {p : Plan} {fees : Table Payment}
    (h : completeCheck B p fees) (k : wraps a b x y B) : Deck a b x y := by
  intro D Y Z pZ l s t d u q w
  obtain ⟨e₁,e₂,lo,hi,left,right,hh⟩ := k
  refine ⟨B,p,fees,h,e₁,e₂,?_⟩
  grind

theorem Deck.clip (sub : Deck a c x z) (h : clipOK a b x y c z) : Deck a b x y := by
  intro D Y Z p l s t d u q w
  unfold clipOK at h
  have upper : D ≤ c := by grind
  exact sub D Y Z p l s t d upper q (by grind)

theorem Deck.joinD (left : Deck a c x y) (right : Deck c b x y) : Deck a b x y := by
  intro D Y Z p l s t d u q w
  by_cases f : D ≤ c
  · exact left D Y Z p l s t d f q w
  exact right D Y Z p l s t (by grind) u q w

theorem Deck.joinY (left : Deck a b x z) (right : Deck a b z y) : Deck a b x y := by
  intro D Y Z p l s t d u q w
  by_cases f : Y ≤ z
  · exact left D Y Z p l s t d u q f
  exact right D Y Z p l s t d u (Or.inr (by grind)) w

/- This one constant plan covers all small maxima. The negative
   failure cap prevents any need for a sender cost partition. -/
def initial : Box := ⟨0,1/10,0,1/10,1/10,572/1000000,573/1000000⟩
def initialPlan : Plan :=
  let lim : Limits := ⟨1/10,12/100,6/5,102/1000,0⟩
  let inp : Inbox := ⟨222/1000, -1/1000,⟨102/1000,102/1000,102/1000⟩⟩
  let nilCost : PriceList := ⟨0,0,0,0,0,0,[]⟩
  let table : Table PriceList := ⟨nilCost,nilCost,nilCost⟩
  ⟨⟨9/20,9/20,9/20,9/20,9/20⟩,⟨lim,lim,lim⟩,.direct inp table,inp,table,inp,table⟩
def initialPay : Table Payment := ⟨.simple (1/10),.simple (1/10),.simple (1/10)⟩

theorem smallPlan : completeCheck initial initialPlan initialPay := by decide +kernel

theorem Deck.cover (g : Deck (1/10) (42/100) 0 (209/1000)) {D Y Z : Rat}
    (p : 0 ≤ Z) (l : Z ≤ Y) (s : Y ≤ D) (t : D+Y+Z ≤ 417/1000) : Enclosed D Y Z := by
  by_cases h : D ≤ 1/10
  · refine ⟨initial,initialPlan,initialPay,smallPlan,rfl,rfl,?_⟩
    change 0 ≤ D ∧ D ≤ 1/10 ∧ 0 ≤ Y ∧ Y ≤ 1/10 ∧ Z ≤ 1/10
    grind
  exact g D Y Z p l s t (by grind) (by grind) (Or.inl rfl) (by grind)

end Private617.Rank
set_option pp.fullNames true in
#print axioms Private617.Rank.Deck.leaf
set_option pp.fullNames true in
#print axioms Private617.Rank.Deck.cover
