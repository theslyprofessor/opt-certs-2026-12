/- Derived from DemandLedger.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760Collected
import LowTry1760LightOffers
import LowTry1760HeavyCredit
import LowTry1760HeavySheet

/-! Assemble the two row types without exchanging any choices after
    the prescribed vertices are found. -/
noncomputable section
open Classical Private617 FixGraph.Front.Inversion FixGraph.Front.Replacement
namespace FixGraph.Front.Extension
set_option maxHeartbeats 6000000
set_option maxRecDepth 48000

variable {V : Type} [Space V] {G : Graph V} {P L W : V → Prop}
variable {r : Int} {ρ e : Rat} {v : Row} {i : V} {A H : V → V → Prop} {k : V → Int}

def heavyShift (G : Graph V) (H : V → V → Prop) (ρ e σ : Rat) (i : V) :=
  drift H ρ i + surplus G H ρ i/(2*σ-e) + e/2

def heavyEarned (G : Graph V) (H : V → V → Prop) (ρ e σ : Rat) (i : V) (f : V → Rat) :=
  let γ := heavyShift G H ρ e σ i
  Issued G (H i) (H i) ρ (σ+γ) σ (2*(γ-drift H ρ i)-ρ) (σ-e/2) f

def lightEarned (G : Graph V) (P : V → Prop) (A : V → V → Prop)
    (ρ e : Rat) (v : Row) (i : V) (l : Rat) (f : V → Rat) :=
  Issued G (lightPart G P A i) (sole G P i) ρ l
    (lightBase v e l) (lightQuota v l) (lightDenom v e l) f

/-- Full fixed-credit output, including all width choices. -/
structure Ledger (G : Graph V) (P L W : V → Prop) (A H : V → V → Prop)
    (ρ e : Rat) (v : Row) (l : V → Rat) (F : V → V → Rat) : Prop where
  chosen : ∀ i, L i → Chosen G P W i v ρ e (l i)
  lit : ∀ i, L i → lightEarned G P A ρ e v i (l i) (F i)
  heavy : ∀ i, heavyLabels P L i → heavyEarned G H ρ e v.s i (F i)
  nn : ∀ i, P i → ∀ x, 0 ≤ F i x
  demanded : demanded G P (primary G P L A H) ρ v.s (collected P F)

theorem demandLedger (frame : Frame G P r) (order : num V = r*r+1)
    (pρ : 0 < ρ) (ep : ρ ≤ e) (unit : (r:Rat)*ρ=1) (g : LightGuard v e)
    (t : Removed G P L W A k (v.w*(r:Rat)) (v.V*(r:Rat)))
    (slots : ∀ i, L i → Places (r-size (sole G P i)) (k i) (1-v.w-v.p0))
    (small : ∀ i, L i → ((r-size (sole G P i):Int):Rat)*ρ ≤ v.a)
    (split : IsSplit W (heavyLabels P L) H) :
    ∃ l F, Ledger G P L W A H ρ e v l F := by
  let select := fun i => chooseThreshold G P W i g (Rat.le_of_lt pρ)
  let l := fun i => choose (select i)
  have chosen (i : V) : Chosen G P W i v ρ e (l i) := choose_spec (select i)
  let γ := heavyShift G H ρ e v.s
  let C := fun i => if L i then sole G P i else H i
  let q := fun i => if L i then l i else v.s+γ i
  let u := fun i => if L i then lightBase v e (l i) else v.s
  let m := fun i => if L i then lightQuota v (l i) else 2*(γ i-drift H ρ i)-ρ
  let b := fun i => if L i then lightDenom v e (l i) else v.s-e/2
  have sigma := g.sigma
  have high := g.top
  have offer (i : V) (_ : P i) :
      ∃ f, Earned G (primary G P L A H i) (C i) ρ (q i) (u i) (m i) (b i) f := by
    by_cases li : L i
    · simp only [primary,C,q,u,m,b,if_pos li]
      exact lightOffer g pρ ep unit frame t (slots i li) li (small i li) (chosen i)
    simp only [primary,C,q,u,m,b,if_neg li]
    have sizeB : (size (H i):Rat)*ρ=1+drift H ρ i := by unfold drift; grind
    have res : slack2 G (H i) ρ = 2*surplus G H ρ i := by
      unfold slack2 surplus unpaid drift
      grind
    exact (heavyIssue frame (Rat.le_of_lt pρ) unit ep sigma (by grind)
      sizeB res (γ:=γ i) rfl).2.2.2
  obtain ⟨F,h,_,need⟩ := issueAll frame order frame.order (primarySplit t split)
    pρ (by grind) unit (σ:=v.s) (by grind) offer
  refine ⟨l,F,fun i _ => chosen i,?_,?_,fun i pi x => (h i pi).nn x,need⟩
  · intro i li
    have a := h i (t.sub i li)
    simp only [primary,C,q,u,m,b,if_pos li] at a
    exact a
  intro i pi
  have a := h i pi.1
  simp only [primary,C,q,u,m,b,if_neg pi.2] at a
  exact a

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.demandLedger
