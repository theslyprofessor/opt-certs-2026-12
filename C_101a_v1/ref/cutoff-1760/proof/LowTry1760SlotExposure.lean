/- Derived from SlotExposure.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760SlotLoss
noncomputable section
open Classical
namespace FixGraph.Front.Replacement
open FixGraph.Front.Inversion
set_option maxHeartbeats 5100000
set_option maxRecDepth 60000

variable {V U : Type} [Space V] [Space U] {G : Graph V}
variable {P Q A L H O T W skip : V → Prop} {B : V → V → Prop}
variable {m d : V → Int} {f : V × U → V} {r : Int}

def supplies (G : Graph V) (P O W A : V → Prop) (B : V → V → Prop)
    (f : V × U → V) (i x : V) (a : V × U) :=
  choices G P O W A B f i a ∧ duoOffer slotLead (slotExtra G O W f) i a x

structure Slots (G : Graph V) (P O W skip T : V → Prop) (B : V → V → Prop)
    (m d : V → Int) (f : V × U → V) : Prop where
  service : OfferedService G P O W skip m d f
  sub : ∀ i, O i → P i
  direct : ∀ i, T i → P i
  idle : ∀ i, O i → ¬T i
  disjoint : ∀ i j x, P i → P j → B i x → B j x → i=j
  fixed : ∀ i, O i → B i=sole G P i

theorem actualSlots (service : OfferedService G P O W skip m d f)
    (heavy : HasHeavy G P L W) (joint : ∀ i, I (P i)=I (H i)+I (L i))
    (split : IsSplit W H B) (sub : ∀ i, Q i → P i) (req : ∀ i, T i → Q i)
    (idle : ∀ i, O i ↔ Q i ∧ ¬T i) (light : ∀ i, O i → L i) :
    Slots G P O W skip T (mixedBlocks G P L B) m d f :=
  ⟨service,fun i a => sub i ((idle i).mp a).1,fun i a => sub i (req i a),
    fun i a => ((idle i).mp a).2,mixedDisjoint heavy joint split,
    fun i a => if_pos (light i a)⟩

variable (s : Slots G P O W skip T B m d f)
include s

/-- A supplied point in label l is either a direct draw from l, or an
unblocked replacement in an idle row. -/
theorem Slots.occurs {l i x : V} {a : V × U} (pl : P l) (b : B l x)
    (ti : T i) (u : supplies G P O W A B f i x a) :
    (l=i ∧ a.1=x ∧ ∀ y, A y → ¬G.adj x y) ∨
    (O l ∧ active G O W a.1 ∧ f a=x ∧ ¬skip x ∧ ¬P x) := by
  have direct (e : x=a.1) :
      l=i ∧ a.1=x ∧ ∀ y, A y → ¬G.adj x y := by
    subst x
    exact ⟨s.disjoint l i _ pl (s.direct i ti) b u.1.1.1,rfl,u.1.1.2⟩
  rcases u.2 with eq|eq
  · exact Or.inl (direct eq)
  unfold slotExtra at eq
  by_cases act : active G O W a.1
  · rw [if_pos act] at eq
    obtain ⟨j,oj,edge,z⟩ := slotLegal s.service s.sub u.1.2 act
    have t : B j x := by rw [eq,s.fixed j oj];exact z.1.1
    have lj := s.disjoint l j x pl (s.sub j oj) b t
    refine Or.inr ⟨lj.symm ▸ oj,act,eq.symm,?_,?_⟩
    · rw [eq]
      exact z.2
    · rw [eq]
      exact missedOutside edge z
  · rw [if_neg act] at eq
    exact Or.inl (direct eq)

theorem Slots.directCount {l i x : V} (pl : P l) (b : B l x)
    (non : ¬O l) (ti : T i) (A : V → Prop) :
    size (supplies G P O W A B f i x) ≤ I (i=l)*num U := by
  have h (a : V × U) (t : supplies G P O W A B f i x a) : i=l ∧ a.1=x :=
    let e := (s.occurs pl b ti t).resolve_right fun g => non g.1
    ⟨e.1.symm,e.2.1⟩
  by_cases e : i=l
  · rw [pos e,Int.one_mul]
    have u : size (supplies G P O W A B f i x) ≤ size (fun a : V × U => a.1=x) :=
      sizeMono fun a y => (h a y).2
    rw [sizePairs (fun y => y=x),show size (fun y => y=x)=1 from sing x,Int.mul_one] at u
    exact u
  · have u (a : V × U) : ¬supplies G P O W A B f i x a := fun t => e (h a t).1
    unfold size
    rw [eq (fun a => neg (u a)),const,Int.mul_zero,neg e,Int.zero_mul]
    exact Int.le_refl _

theorem Slots.idleCount {l x : V} (ol : O l) (b : B l x) (A : V → Prop) (mn : 0 ≤ m l) :
    onS T (fun i => size (supplies G P O W A B f i x)) ≤ m l := by
  have d₀ (i j x : V) (ti : T i) (tj : T j) := s.disjoint i j x (s.direct i ti) (s.direct j tj)
  have u {i : V} {a : V × U} (ti : T i) (h : supplies G P O W A B f i x a) :
      active G O W a.1 ∧ f a=x ∧ ¬skip x ∧ ¬P x :=
    ((s.occurs (s.sub l ol) b ti h).resolve_left fun g => s.idle l ol (g.1.symm ▸ ti)).2
  by_cases p : P x
  · have z (i : V) (ti : T i) : size (supplies G P O W A B f i x) = 0 := by
      have k (a : V × U) : ¬supplies G P O W A B f i x a := fun h => (u ti h).2.2.2 p
      unfold size
      rw [eq (fun a => neg (k a)),const,Int.mul_zero]
    rw [onEq z,onConst,Int.mul_zero]
    exact mn
  · have k : onS T (fun i => size (supplies G P O W A B f i x)) ≤
        occupancy (fun a => active G O W a.1) f x := by
      apply countOnce (B:=B) d₀
      intro i a ti h
      exact ⟨h.1.1.1,(u ti h).1,(u ti h).2.1⟩
    have c := s.service.loads x
    rw [s.fixed l ol] at b
    rw [slotCapacity,if_neg p,columnAt s.sub ol b] at c
    exact Int.le_trans k c

end FixGraph.Front.Replacement
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.Slots.directCount
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.Slots.idleCount
