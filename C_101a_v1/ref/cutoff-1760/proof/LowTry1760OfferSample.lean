/- Derived from OfferSample.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760OfferEdges
import LowTry1760OfferLimit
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

def taken (T : J → Prop) (O : J → Y → V → Prop) (t : J → Y) (x : V) :=
  ∃ i, T i ∧ O i (t i) x

/-- Within a single option of one origin, different labels must
already avoid each other. Distinct origins are handled by sampling. -/
def sameOrigin (G : Graph V) (Q : V → Prop) (B : V → V → Prop)
    (T : J → Prop) (O : J → Y → V → Prop) (p : J → Y → Rat) : Prop :=
  ∀ k b i j x y, T k → 0 < p k b → Q i → Q j → B i x → B j y →
    O k b x → O k b y → G.adj x y → i=j

/-- A required label is supplied directly, or every attack on its pivot
causes the attacking option to carry a replacement in this same label. -/
def supply (G : Graph V) (Q A : V → Prop) (B : V → V → Prop)
    (T : J → Prop) (O : J → Y → V → Prop) (p : J → Y → Rat) : Prop :=
  ∀ i, Q i → (∃ k, T k ∧ ∀ b, 0 < p k b → ∃ x, B i x ∧ O k b x) ∨
    ((∀ y, A y → ¬G.adj i y) ∧
     ∀ k b y, T k → 0 < p k b → O k b y → G.adj i y → ∃ x, B i x ∧ O k b x)

omit [Space V] [Space J] [Space Y] in
theorem fallbackOffers (cover : supply G Q A B T O p) {t : J → Y}
    (active : ∀ i, T i → 0 < p i (t i)) (i : V) (a : Q i)
    (none : ¬∃ x, B i x ∧ taken T O t x) :
    (∀ y, A y → ¬G.adj i y) ∧ (∀ y, taken T O t y → ¬G.adj i y) := by
  rcases cover i a with ⟨k,h,g⟩ | ⟨quiet,g⟩
  · obtain ⟨x,b,ox⟩ := g (t k) (active k h)
    exact (none ⟨x,b,k,h,ox⟩).elim
  · refine ⟨quiet,?_⟩
    rintro y ⟨k,h,oy⟩ hit
    obtain ⟨x,b,ox⟩ := g k (t k) y h (active k h) oy hit
    exact none ⟨x,b,k,h,ox⟩

/-- Direct ordered-cost criterion for an independent extension. The factor
two on unary hazards permits the threshold two on the combined sum.
Multiple sampled replacements in a row do not multiply the row count. -/
theorem sampleOffers (defaultOption : Y)
    (bound : cap G (allV V) r) (pivots : Free G (allV V) P)
    (prescribed : Free G (allV V) A) (sub : ∀ i, Q i → P i)
    (law : ∀ i, T i → BundleLaw (p i))
    (localCheck : sameOrigin G Q B T O p) (cover : supply G Q A B T O p)
    (cheap : conflictScore G P A B T (offerMean O p) < 2) :
    size A+size Q ≤ r := by
  let F := offerCharge G P A B O
  have diag (i : J) (x y : Y) : F i i x y=F i i x x := by
    simp only [F,offerCharge,if_true]
  have bill : bundleScore T p F < 2 := by
    unfold F
    rw [offerScore G P A B O law]
    exact cheap
  obtain ⟨t,active,one,two⟩ :=
    safeBundle defaultOption law F diag (fun _ _ _ _ _ _ => offerChargeNN _ _ _ _ _ _ _ _ _) bill
  refine offerLimit (B:=B) (S:=taken T O t) bound pivots prescribed sub ?_ ?_
    (fallbackOffers cover active)
  · rintro x y ⟨i,h,ox⟩ ay adj
    have v := one i h
    rw [show F i i (t i) (t i) = 2*hazard G A (offered O i (t i)) from if_pos rfl] at v
    have := dangerCost ox ay adj
    grind
  · rintro i j x y qi qj bx by' ⟨k,hk,ox⟩ ⟨l,hl,oy⟩ adj
    by_cases e : k=l
    · subst l
      exact localCheck k (t k) i j x y hk (active k hk) qi qj bx by' ox oy adj
    by_cases u : i=j
    · exact u
    have v := two k l hk hl e
    unfold F at v
    simp only [offerCharge,if_neg e,if_neg (Ne.symm e)] at v
    have a := crossingCost (sub i qi) (sub j qj) u bx by' ox oy adj
    have b := crossingCost (sub j qj) (sub i qi) (Ne.symm u) by' bx oy ox (G.sym adj)
    grind

end FixGraph.Front.Replacement
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.sampleOffers
