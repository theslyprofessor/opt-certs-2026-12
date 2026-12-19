/- Derived from ReserveSlot.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760PrefixService
noncomputable section
open Classical
namespace FixGraph.Front.Replacement
set_option maxHeartbeats 4900000
set_option maxRecDepth 60000

variable {V U : Type} [Space V] [Space U]
variable {G : Graph V} {P O W skip : V → Prop}
variable {d m : V → Int}

/-- A pivot of a supported row can never be a missed column there.
Use this otherwise unavailable place to record lost atoms. -/
def offeredList (G : Graph V) (P skip : V → Prop) (i x : V) :=
  fun z => misses G (sole G P i) x z ∧ ¬skip z

def reserveSlot (G : Graph V) (P O skip : V → Prop) (x z : V) :=
  ∃ i, O i ∧ G.adj x i ∧ (offeredList G P skip i x z ∨ z=i)

def slotCapacity (G : Graph V) (P O : V → Prop) (m d : V → Int) (z : V) :=
  if P z then d z else colCap G P O m z

def BlockedPrefixes (G : Graph V) (P O W skip : V → Prop) (n : Int) (m d : V → Int) :=
  ∀ i x, O i → W x → G.adj x i →
    n * size (through G P W i x) ≤ size (offeredList G P skip i x) * m i + d i

omit [Space V] in
theorem slotAt (oneLight : OneLight G O W) {x i : V} (wx : W x)
    (li : O i) (a : G.adj x i) (z : V) :
    reserveSlot G P O skip x z ↔ offeredList G P skip i x z ∨ z=i := by
  constructor
  · rintro ⟨j,lj,e,q⟩
    rw [oneLight x i j wx li lj a e]
    exact q
  · exact fun p => ⟨i,li,a,p⟩

omit [Space V] in
theorem slotRow (free : Free G (allV V) P) {x i z : V} (pi : P i)
    (h : offeredList G P skip i x z ∨ z=i) : sole G P i z := by
  rcases h with h|e
  · exact h.1.1
  · subst z
    exact ⟨G.refl _,fun j pj a => free.sep j i pj pi (G.sym a)⟩

omit [Space V] in
theorem missedOutside {x i z : V} (a : G.adj x i) (h : offeredList G P skip i x z) :
    ¬P z := by
  intro p
  have zi := h.1.1.2 z p (G.refl z)
  exact h.1.2 (zi.symm ▸ a)

theorem slotTotal {x i : V} (subO : ∀ j, O j → P j)
    (oneLight : OneLight G O W) (wx : W x) (li : O i) (a : G.adj x i)
    (skip : V → Prop) (m d : V → Int) :
    onS (reserveSlot G P O skip x) (slotCapacity G P O m d) =
      size (offeredList G P skip i x)*m i+d i := by
  have split (z : V) : I (reserveSlot G P O skip x z) =
      I (offeredList G P skip i x z) + I (z=i) := by
    rw [slotAt oneLight wx li a]
    by_cases p : z=i
    · subst z
      have n : ¬offeredList G P skip i x i := fun h => h.1.2 a
      simp [n,I]
    · simp [p,I]
  have old (z : V) (q : offeredList G P skip i x z) : slotCapacity G P O m d z = m i := by
    rw [slotCapacity,if_neg (missedOutside a q)]
    exact columnAt subO li q.1.1 m
  rw [cut (A:=offeredList G P skip i x) (B:=fun z => z=i) split,onEq old,
    onConst,onOne,slotCapacity,if_pos (subO i li)]

end FixGraph.Front.Replacement
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.slotTotal
