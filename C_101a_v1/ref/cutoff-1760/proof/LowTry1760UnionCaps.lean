/- Derived from UnionCaps.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760PartVolume
import LowTry1760AffineVolume
import Corners
noncomputable section
open Classical
namespace FixGraph.Front.Replacement
open FixGraph.Front.Inversion
set_option maxHeartbeats 4400000
set_option maxRecDepth 60000

variable {V J : Type} [Space V] [Space J]
variable {G : Graph V} {X : V → Prop} {T S : J → Prop}
variable {B : J → V → Prop} {r : Int} {R : Rat}

/-- A family of disjoint sets splits every one of its subunions. -/
theorem blockSplit (disjoint : ∀ i j x, T i → T j → B i x → B j x → i = j)
    (sub : ∀ i, S i → T i) :
    IsSplit (fun x => ∃ i, S i ∧ B i x) S B := by
  intro f
  change _ = onS S (fun i => sum (fun x => I (B i x) * f x))
  rw [onSum]
  apply eq
  intro x
  have e : onS S (fun i => I (B i x) * f x) =
      size (fun i => S i ∧ B i x) * f x := by
    unfold onS size
    simp only [both,← Int.mul_assoc,mulR]
  rw [e]
  by_cases p : ∃ i, S i ∧ B i x
  · obtain ⟨i,m,b⟩ := p
    have n : 1 ≤ size (fun j => S j ∧ B j x) := notEmpty (x:=i) ⟨m,b⟩
    have l : size (fun j => S j ∧ B j x) ≤ 1 :=
      szLeOne fun j k a c => disjoint j k x (sub j a.1) (sub k c.1) a.2 c.2
    rw [pos (show ∃ j, S j ∧ B j x from ⟨i,m,b⟩),
      show size (fun j => S j ∧ B j x) = 1 by omega]
  · have z : size (fun i => S i ∧ B i x) = 0 := by
      unfold size
      rw [eq (fun i => neg (show ¬(S i ∧ B i x) from fun h => p ⟨i,h⟩)),const,Int.mul_zero]
    rw [neg p,z]

omit [Space J] in
theorem tangentAll (t : Tangents G r) (hr : 0 ≤ r) (X : V → Prop)
    (l : Int) (nnl : 0 ≤ l) (ul : l ≤ r) :
    vol G X ≤ (size X-l*r)*(size X-l*r) + 2*r*size X - l*r*r + r*l*(l-1) := by
  by_cases a : 2 ≤ l
  · exact t X l a ul
  have d : 0 ≤ debt G X := by
    rw [debtSum]
    exact nonneg fun _ => Int.mul_nonneg (nn _) (sz _)
  unfold debt at d
  have s := Int.mul_nonneg hr (sz X)
  have p : l=0 ∨ l=1 := by omega
  rcases p with h|h <;> rw [h] <;> grind

def gapAt (B : J → V → Prop) (r : Int) (i : J) := size (B i) - r

def offGain (B : J → V → Prop) (r : Int) (i j : J) :=
  gapAt B r i * gapAt B r j + r -
    I (j=i) * (gapAt B r i * gapAt B r i + r)

theorem capOffSum (s : IsSplit X S B) (r : Int) :
    onS S (fun i => onS S (offGain B r i)) =
    (size X-size S*r)*(size X-size S*r) - deficitSq S B r + r*size S*(size S-1) := by
  have signed : onS S (gapAt B r) = size X-size S*r := by
    unfold gapAt
    rw [onSub,s.total,onConst]
  have diagonal : onS S (fun i => gapAt B r i * gapAt B r i) = deficitSq S B r := by
    unfold deficitSq gapAt
    apply onEq
    intro i _
    grind
  have line (i : J) (a : S i) : onS S (offGain B r i) =
      (size X-size S*r) * gapAt B r i + size S*r - (gapAt B r i * gapAt B r i + r) := by
    have delta (n : Int) : onS S (fun j => I (j=i)*n) = n := by
      rw [cut (dropPoint S i a),onOne,
        onEq (P:=fun j => S j ∧ j≠i) (f:=fun j => I (j=i)*n) (g:=fun _ => 0)
          (fun j h => by rw [neg h.2,Int.zero_mul]),onConst,
        pos (show i=i from rfl)]
      grind
    unfold offGain
    rw [onSub,onAdd,onConst,onMul,signed,delta,Int.mul_comm (gapAt B r i)]
  rw [onEq line,onSub,onAdd,onMul,signed,onConst,onAdd,diagonal,onConst]
  grind

theorem unionCap (t : Tangents G r) (hr : 0 ≤ r)
    (disjoint : ∀ i j x, T i → T j → B i x → B j x → i = j)
    (count : size T ≤ r) (w : J → Rat) (weights : ∀ i, T i → 0 ≤ w i ∧ w i ≤ 1) :
    multi T (fun i => 0 - debt G (B i)) (fun i j => hit G B i j - offGain B r i j) w ≤ 0 := by
  have diagonal (i : J) : hit G B i i - offGain B r i i = 0 := by
    rw [hit,if_pos rfl,offGain,pos (show i=i from rfl),Int.one_mul,Int.sub_self,Int.sub_self]
  have h (Q : J → Prop) (sub : ∀ i, Q i → T i) :
      onS Q (fun i => 0 - debt G (B i)) +
        onS Q (fun i => onS Q (fun j => hit G B i j - offGain B r i j)) ≤ 0 := by
    have s := blockSplit disjoint sub
    have a := s.account G r
    have b := tangentAll t hr (fun x => ∃ i, Q i ∧ B i x) (size Q) (sz _) (by
      have := sizeMono sub
      omega)
    have e := capOffSum s r
    unfold clashes debtIn at a
    simp only [onSub,onConst]
    grind
  have c := weighted (f:=fun i => 0 - debt G (B i))
    (g:=fun i j => hit G B i j - offGain B r i j) diagonal h w weights
  simpa only [Rat.intCast_zero] using c

end FixGraph.Front.Replacement
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.unionCap
