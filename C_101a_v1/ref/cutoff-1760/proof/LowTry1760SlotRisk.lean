/- Derived from SlotRisk.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760SlotColumns
noncomputable section
open Classical
namespace FixGraph.Front.Replacement
open FixGraph.Front.Inversion
set_option maxHeartbeats 5100000
set_option maxRecDepth 60000

variable {V U : Type} [Space V] [Space U] {G : Graph V}
variable {P Q A L H O T W skip : V → Prop} {B : V → V → Prop}
variable {m d : V → Int} {f : V × U → V} {r : Int}

variable {R ρ δ : Rat} {w : V → Rat}

def riskSet (G : Graph V) (A skip : V → Prop) (B : V → V → Prop) (l x : V) :=
  B l x ∧ ¬skip x ∧ ∃ y, A y ∧ G.adj x y

theorem suppliedAtom {i x : V} (h : 0 < slotFlow G P O W A B f i x) :
    ∃ a, supplies G P O W A B f i x a := by
  apply Classical.byContradiction
  intro bad
  have z (a : V × U) : ¬supplies G P O W A B f i x a := fun t => bad ⟨a,t⟩
  have zero : size (supplies G P O W A B f i x) = 0 := by
    unfold size
    rw [eq (fun a => neg (z a)),const,Int.mul_zero]
  let C := choices G P O W A B f i
  let S := fun a => duoOffer slotLead (slotExtra G O W f) i a x
  have z' : slotFlow G P O W A B f i x =
      (size (supplies G P O W A B f i x):Rat)/(size C:Rat) := uniformCount C S
  rw [z',zero,Rat.intCast_zero,Rat.div_def,Rat.zero_mul] at h
  grind

variable (s : Slots G P O W skip T B m d f)
include s

/-- A positive contribution on a prohibited neighbor must come from
an active demand in W. Blocked positions never supply it. -/
theorem Slots.riskOrigin {i x : V} (_ti : T i) (danger : ∃ y, A y ∧ G.adj x y)
    (h : 0 < slotFlow G P O W A B f i x) :
    (∃ v, B i v ∧ W v) ∧ ∃ l, O l ∧ riskSet G A skip B l x := by
  obtain ⟨a,u⟩ := suppliedAtom h
  have outside : x≠a.1 := by
    rintro eqn
    obtain ⟨y,ay,adj⟩ := danger
    rw [eqn] at adj
    exact u.1.1.2 y ay adj
  have eqn : x=slotExtra G O W f i a := u.2.resolve_left outside
  by_cases act : active G O W a.1
  · rw [slotExtra,if_pos act] at eqn
    obtain ⟨l,ol,_,miss⟩ := slotLegal s.service s.sub u.1.2 act
    refine ⟨⟨a.1,u.1.1.1,act.1⟩,l,ol,?_,?_,danger⟩
    · rw [eqn,s.fixed l ol]
      exact miss.1.1
    · rw [eqn]
      exact miss.2
  · rw [slotExtra,if_neg act] at eqn
    exact (outside eqn).elim

variable (pr : 0 ≤ ρ) (unit : (num U:Rat)*ρ=R)
variable (ready : ∀ i, T i → 0 < slotMass G P O W A B f ρ i)
variable (ordinary : ∀ i, O i → 0 ≤ m i ∧ (m i:Rat) ≤ (num U:Rat)*w i)
variable (floor : ∀ i v, T i → B i v → W v → δ ≤ slotMass G P O W A B f ρ i)

include pr ready floor in
theorem Slots.riskCost {x l : V} (ol : O l) (b : B l x) (mn : 0 ≤ m l)
    (danger : ∃ y, A y ∧ G.adj x y) :
    δ*rows T (fun i => slotFlow G P O W A B f i x) ≤ (m l:Rat)*ρ := by
  have a := s.idleBill pr ready (u:=fun _ => 1) (fun _ _ => by grind) ol b mn
  simp only [Rat.one_mul] at a
  apply Rat.le_trans _ a
  rw [←qMul]
  apply qMono
  intro i ti
  unfold rawFlow
  have h : 0 ≤ slotFlow G P O W A B f i x :=
    offerMeanNN (O:=duoOffer slotLead (slotExtra G O W f)) (slotLawValid pr (ready i ti)) x
  by_cases z : 0 < slotFlow G P O W A B f i x
  · obtain ⟨v,hv,zv⟩ := (s.riskOrigin ti danger z).1
    exact Rat.mul_le_mul_of_nonneg_right (floor i v ti hv zv) h
  · have e : slotFlow G P O W A B f i x=0 := by grind
    rw [e,Rat.mul_zero,Rat.mul_zero]
    exact Rat.le_refl

include pr unit ready ordinary floor

theorem Slots.riskPoint (x : V) :
    δ*rows T (fun i => slotFlow G P O W A B f i x*(I (∃ y, A y ∧ G.adj x y):Rat)) ≤
    rows O (fun l => w l*R*(I (riskSet G A skip B l x):Rat)) := by
  have cap (l : V) (ol : O l) : (m l:Rat)*ρ ≤ w l*R := by
    have h := Rat.mul_le_mul_of_nonneg_right (ordinary l ol).2 pr
    rw [←unit]
    grind
  have n (l : V) (ol : O l) : 0 ≤ w l*R*(I (riskSet G A skip B l x):Rat) :=
    Rat.mul_nonneg (Rat.le_trans (Rat.mul_nonneg
      (Rat.intCast_nonneg.mpr (ordinary l ol).1) pr) (cap l ol)) (Rat.intCast_nonneg.mpr (nn _))
  by_cases danger : ∃ y, A y ∧ G.adj x y
  · simp only [pos danger,Rat.intCast_ofNat,Rat.mul_one]
    by_cases a : ∃ i, T i ∧ 0 < slotFlow G P O W A B f i x
    · obtain ⟨i,ti,hi⟩ := a
      obtain ⟨l,ol,u⟩ := (s.riskOrigin ti danger hi).2
      have v := rowAtom (f:=fun l => w l*R*(I (riskSet G A skip B l x):Rat)) ol n
      rw [pos u,Rat.intCast_ofNat,Rat.mul_one] at v
      exact Rat.le_trans (s.riskCost pr ready floor ol u.1 (ordinary l ol).1 danger)
        (Rat.le_trans (cap l ol) v)
    · have z (i : V) (ti : T i) : slotFlow G P O W A B f i x = 0 := by
        have h : 0 ≤ slotFlow G P O W A B f i x :=
          offerMeanNN (O:=duoOffer slotLead (slotExtra G O W f)) (slotLawValid pr (ready i ti)) x
        have h' : ¬ 0 < slotFlow G P O W A B f i x := fun t => a ⟨i,ti,t⟩
        grind
      rw [qEq z,qConst,Rat.mul_zero,Rat.mul_zero]
      exact qNonneg n
  · simp only [neg danger,Rat.intCast_zero,Rat.mul_zero,qConst]
    exact qNonneg n

/-- The unary contribution can be charged to unblocked ordinary
contacts. The mass floor is needed only on origins meeting W. -/
theorem Slots.riskBill :
    δ*rows T (fun i => hazard G A (slotFlow G P O W A B f i)) ≤
      rows O (fun l => w l*R*(size (riskSet G A skip B l):Rat)) := by
  have a : rows (allV V) (fun x =>
      δ*rows T (fun i => slotFlow G P O W A B f i x*(I (∃ y, A y ∧ G.adj x y):Rat))) ≤
      rows (allV V) (fun x => rows O (fun l => w l*R*(I (riskSet G A skip B l x):Rat))) :=
    qMono fun x _ => s.riskPoint pr unit ready ordinary floor x
  rw [qMul,←exchangeRows T (allV V) (fun i x =>
    slotFlow G P O W A B f i x*(I (∃ y, A y ∧ G.adj x y):Rat)),
    ←exchangeRows O (allV V) (fun l x => w l*R*(I (riskSet G A skip B l x):Rat))] at a
  apply Rat.le_trans a
  apply qMono
  intro l _
  rw [qMul,indicatorSize]
  exact Rat.le_refl

end FixGraph.Front.Replacement
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.Slots.riskBill
