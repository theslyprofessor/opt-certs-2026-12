/- Derived from SevenWindow.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760SevenLists
import LowTry1760FlowCorners
import LowTry1760FlatCharge
noncomputable section
open Classical Private617
namespace FixGraph.Front.Inversion
open FixGraph.Front.Replacement
set_option maxHeartbeats 6200000
set_option maxRecDepth 62000

variable {V : Type} [Space V] {S T P : V → Prop} {x l i j : V} {N : V → V → Rat}
variable {z E H HD L d y extra : Rat} {m a u : V → Rat}

/-- Pre-service floors z at the distinguished origin x and H−uᵢ
elsewhere. The single loss uᵢ and realization loss aᵢ are shared across
the active origins. Exempt labels may be present in P. -/
structure ListWindow (P T S : V → Prop) (x : V) (m a u : V → Rat) (z E H L : Rat) : Prop where
  hx : P x
  ordinary : ∀ i, T i → ¬S i → P i
  scatter : ∀ i, P i → 0 ≤ u i
  ceiling : rows P u ≤ H-E
  nn : ∀ i, T i → 0 ≤ a i
  small : ∀ i, T i → a i ≤ L
  sum : ∀ i j, T i → T j → i≠j → a i+a j ≤ L
  home : ∀ i, T i → ¬S i → i=x → z-a i ≤ m i
  other : ∀ i, T i → ¬S i → i≠x → H-u i-a i ≤ m i

def nearBase (x : V) (z H : Rat) (a : V → Rat) (i : V) :=
  (if i=x then z else H)-a i

def nearShift (x : V) (E H : Rat) (i : V) :=
  if i=x then 0 else H-E

variable (h : ListWindow P T S x m a u z E H L)
include h

theorem ListWindow.mix (v : SevenRange z E H HD L d y) :
    ∃ π, FixedPool P T S (fun i => H-u i) π m (nearBase x z H a)
      (nearShift x E H) E H := by
  have he := v.he
  have ez := v.ez
  have pd := v.pd
  have eq := v.eq
  have le := v.le
  obtain ⟨π,b⟩ := makeMixture (m:=fun i => H-u i) (D:=E) (E:=H) h.hx
    (by grind) h.scatter h.ceiling (fun _ _ => Rat.le_refl)
  refine ⟨π,b,h.ordinary,?_,?_,?_⟩
  · intro i _ _
    unfold nearShift; split <;> grind
  · intro i ti _
    have := h.small i ti
    unfold nearShift nearBase
    split <;> grind
  intro i ti si
  unfold nearBase nearShift
  by_cases ix : i=x
  · rw [if_pos ix,if_pos ix,Rat.zero_mul]
    have := h.home i ti si ix
    grind
  rw [if_neg ix,if_neg ix]
  have g := h.other i ti si ix
  have t := b.covers i (h.ordinary i ti si)
  grind

theorem ListWindow.atMost (v : SevenRange z E H HD L d y) (k : V)
    (ka : k=l ∨ k=x) :
    InitialLists T S x l (shortAt (nearBase x z H a) (nearShift x E H) k) a z E H L := by
  refine ⟨h.nn,h.small,h.sum,?_,?_,?_⟩
  · intro i _ _ ix
    rw [shortAt,cornerMass,nearBase,nearShift,if_pos ix,if_pos ix,Rat.zero_mul]
    grind
  · intro i _ _ ix _
    rw [shortAt,cornerMass,nearBase,nearShift,if_neg ix,if_neg ix]
    have := v.he
    by_cases c : k=i
    · rw [atom,pos c,Rat.intCast_ofNat]; grind
    rw [atom,neg c,Rat.intCast_zero]; grind
  intro i _ _ ix il
  rw [shortAt,cornerMass,nearBase,nearShift,if_neg ix,if_neg ix,atom,
    neg (show k≠i by grind),Rat.intCast_zero]
  grind

theorem ListWindow.guarantee
    (v : SevenRange z E H HD L d y) (n : 2 ≤ size P)
    (one : size S ≤ 1) (nn : ∀ i j, T i → T j → 0 ≤ N i j)
    (test : ∀ l, P l → x≠l →
      (summarySeven S T x l N nn).cost E H (E-L) HD d y+extra < d) :
    scaledTerms T S m d y N+extra < d := by
  obtain ⟨π,b⟩ := h.mix v
  apply b.finish (Rat.le_of_lt v.pd) v.py nn
  intro k pk
  have choice : ∃ l, P l ∧ x≠l ∧ (k=l ∨ k=x) := by
    by_cases e : k=x
    · obtain ⟨l,pl,ne⟩ := heavyOther n h.hx
      exact ⟨l,pl,ne,Or.inr e⟩
    exact ⟨k,pk,Ne.symm e,Or.inl rfl⟩
  obtain ⟨l,pl,ne,t⟩ := choice
  have a := sevenBound v (h.atMost v k t) one nn
  exact (show ∀ a b t u : Rat, a ≤ b → b+t < u → a+t < u from
    fun _ _ _ _ p q => by grind) _ _ _ _ a (test l pl ne)

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.ListWindow.guarantee
