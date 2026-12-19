/- Derived from Origins.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760FlowLayers
noncomputable section
open Classical Private617
namespace FixGraph.Front.Inversion
open FixGraph.Front.Replacement
set_option maxHeartbeats 5400000
set_option maxRecDepth 60000

variable {J : Type} {T S : J → Prop} {m r B u : J → Rat} {home : J}
variable {a p d L : Rat}

/-- Pre-service masses B, losses u, certified net floors m, and one
exceptional origin home. It may be absent from T entirely. -/
structure Service (T S : J → Prop) (home : J) (m r B u : J → Rat)
    (a p d L : Rat) : Prop where
  pd : 0 < d
  pa : 0 ≤ a
  special : ∀ i, T i → S i → r i=a
  own : ∀ i, T i → ¬S i → i=home → r i=1 ∧ B i=d+L
  other : ∀ i, T i → ¬S i → i≠home → Tier p d L (B i) (r i)
  floor : ∀ i, T i → ¬S i → d+L ≤ B i ∧ B i-u i ≤ m i
  lost : ∀ i, T i → ¬S i → 0 ≤ u i ∧ u i ≤ L
  joint : ∀ i j, T i → T j → ¬S i → ¬S j → i≠j → u i+u j ≤ L

theorem Service.regular (b : Service T S home m r B u a p d L) {i : J}
    (hi : T i) (si : ¬S i) :
    0 < r i ∧ r i ≤ 1 ∧ 0 < m i ∧ d ≤ r i*(B i-L) := by
  obtain ⟨l,h⟩ := b.floor i hi si
  have loss := (b.lost i hi si).2
  have pd := b.pd
  by_cases e : i=home
  · obtain ⟨x,y⟩ := b.own i hi si e
    rw [x]
    grind
  obtain ⟨s,k,_,_,z⟩ := b.other i hi si e
  exact ⟨s,k,by grind,z⟩

theorem Service.cost (b : Service T S home m r B u a p d L) :
    OriginPrice T S m r p d a := by
  refine ⟨?_,b.special,?_,?_⟩
  · intro i hi
    by_cases si : S i
    · rw [b.special i hi si]
      exact b.pa
    exact Rat.le_of_lt (b.regular hi si).1
  · intro i hi si
    obtain ⟨n,_,l,t⟩ := b.regular hi si
    exact oneOrigin (Rat.le_of_lt n) t (b.lost i hi si).2 (b.floor i hi si).2 l
  · intro i j hi hj si sj ne
    obtain ⟨ci,li⟩ := b.floor i hi si
    obtain ⟨cj,lj⟩ := b.floor j hj sj
    have pi := (b.lost i hi si).1
    have pj := (b.lost j hj sj).1
    have uv := b.joint i j hi hj si sj ne
    by_cases x : i=home
    · obtain ⟨ri,bi⟩ := b.own i hi si x
      have hj' := b.other j hj sj (by grind)
      have t := hj'.own b.pd (B:=B i) (by grind) (by grind) pi pj uv li lj
      rw [ri,Rat.one_mul]
      exact t
    by_cases y : j=home
    · obtain ⟨rj,bj⟩ := b.own j hj sj y
      have hi' := b.other i hi si x
      have t := hi'.own b.pd (B:=B j) (by grind) (by grind) pj pi
        (show u j+u i ≤ L by grind) lj li
      rw [rj,Rat.mul_one,Rat.mul_comm (m i) (m j)]
      exact t
    exact (b.other i hi si x).pair (b.other j hj sj y) (Rat.le_of_lt b.pd) pi pj uv li lj

def slotRate (S : J → Prop) (home : J) (a t : Rat) (i : J) :=
  if S i then a else if i=home then 1 else t

/-- The pair corner and the assigned singleton corner both have
this form, with a single floor d and all other floors E. -/
theorem shortService {t E : Rat} (pf : 0 < d) (pa : 0 ≤ a)
    (pt : 0 < t) (ut : t ≤ 1) (de : d ≤ E) (ok : d ≤ t*E)
    (short : ∀ i, T i → ¬S i → i=home → d ≤ m i)
    (long : ∀ i, T i → ¬S i → i≠home → E ≤ m i) :
    OriginPrice T S m (slotRate S home a t) (t*E) d a := by
  let B := fun i => if i=home then d else E
  apply Service.cost (home:=home) (B:=B) (u:=fun _ => 0) (L:=0)
  refine ⟨pf,pa,?_,?_,?_,?_,?_,?_⟩
  · intro i _ si
    rw [slotRate,if_pos si]
  · intro i _ si e
    rw [slotRate,if_neg si,if_pos e]
    unfold B
    rw [if_pos e,Rat.add_zero]
    exact ⟨rfl,rfl⟩
  · intro i _ si ne
    unfold B
    rw [slotRate,if_neg si,if_neg ne,if_neg ne]
    exact tier pt ut pf (by grind)
  · intro i hi si
    unfold B
    by_cases e : i=home
    · have := short i hi si e
      rw [if_pos e]
      grind
    have := long i hi si e
    rw [if_neg e]
    grind
  · intro i _ _; exact ⟨Rat.le_refl,Rat.le_refl⟩
  · intro i j _ _ _ _ _
    grind

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.Service.cost
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.shortService
