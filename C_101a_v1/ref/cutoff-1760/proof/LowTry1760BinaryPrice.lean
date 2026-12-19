/- Derived from BinaryPrice.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760UnionRows
noncomputable section
open Classical
namespace FixGraph.Front.Replacement
set_option maxHeartbeats 3600000
set_option maxRecDepth 60000
variable {V : Type} [Space V]
variable {G : Graph V} {W P L S : V → Prop} {r k : Int}

theorem onRight (S : V → Prop) (f : V → Int) (z : Int) :
    onS S (fun x => f x * z) = onS S f * z := by
  unfold onS
  simp only [←Int.mul_assoc,mulR]

def off (f : V → V → Int) (i j : V) := if i=j then 0 else f i j

theorem offSum (S : V → Prop) (f : V → V → Int) :
    onS S (fun i => onS S (off f i)) =
      onS S (fun i => onS S (f i)) - onS S (fun i => f i i) := by
  rw [←onSub]
  apply onEq
  intro i si
  have b : onS S (fun j => I (j=i)) = 1 := by
    rw [onI]
    have e : size (fun j => S j ∧ j=i) = size (fun j => j=i) := by
      apply szEq
      intro j
      exact ⟨And.right,fun h => ⟨h.symm ▸ si,h⟩⟩
    exact e.trans (sing i)
  have h : onS S (off f i) = onS S (fun j => f i j - I (j=i) * f i i) := by
    apply onEq
    intro j _
    by_cases e : i=j
    · subst j
      simp [off,I]
    · simp [off,I,e,Ne.symm e]
  rw [h,onSub,onRight,b,Int.one_mul]

def unary (G : Graph V) (P W : V → Prop) (r k : Int) (i : V) :=
  2*gRow G P W i + 2*(size W-k*r)*bDef G P r i - 2*r*k

def binary (G : Graph V) (P : V → Prop) (r : Int) (i j : V) :=
  eRow G P i j - bDef G P r i * bDef G P r j - r

def start (G : Graph V) (W : V → Prop) (r k : Int) :=
  beta G W r k + (size W-k*r)*(size W-k*r) + r*k*(k-1)

theorem diagPrice (frame : Frame G P r) (subP : ∀ i, S i → P i) :
    onS S (fun i => binary G P r i i) =
    size S*(r*r-r) - 2*r*onS S (bDef G P r) := by
  rw [←onConst,←onMul,←onSub]
  apply onEq
  intro i si
  have e : eRow G P i i = size (sole G P i) * size (sole G P i) :=
    cliqueVol (frame.rows i (subP i si))
  rw [binary,e]
  unfold bDef
  grind

theorem offPrice (frame : Frame G P r) (subP : ∀ i, S i → P i) :
    onS S (fun i => onS S (off (binary G P r) i)) =
      onS S (fun i => onS S (eRow G P i)) -
      onS S (bDef G P r)*onS S (bDef G P r) - size S*(size S*r) -
      (size S*(r*r-r) - 2*r*onS S (bDef G P r)) := by
  rw [offSum,diagPrice frame subP]
  have e (i : V) : onS S (binary G P r i) =
      onS S (eRow G P i) - bDef G P r i*onS S (bDef G P r) - size S*r := by
    unfold binary
    rw [onSub,onSub,onMul,onConst]
  simp only [e,onSub,onRight,onConst]
  rw [Int.mul_assoc (size S) (size S) r]

theorem onePrice (S W P : V → Prop) (G : Graph V) (r k : Int) :
    onS S (unary G P W r k) = 2*onS S (gRow G P W) +
      2*(size W-k*r)*onS S (bDef G P r) - size S*(2*r*k) := by
  unfold unary
  rw [onSub,onAdd,onMul,onMul,onConst]

/-- The unweighted subset inequality at the exact slope k+|S|. -/
theorem binaryPrice (frame : Frame G P r) (tangent : Tangents G r)
    (heavy : HasHeavy G P L W) (subL : ∀ i, L i → P i)
    (hk : 2 ≤ k) (enough : k+size L ≤ r)
    (subS : ∀ i, S i → L i) :
    onS S (unary G P W r k) + onS S (fun i => onS S (off (binary G P r) i)) ≤
      start G W r k := by
  have szS := sz S
  have szL := sizeMono subS
  have u := tangent (group G P W S) (k+size S) (by omega) (by omega)
  rw [groupVol heavy subL subS,groupSize heavy subL subS r] at u
  rw [onePrice,offPrice frame (fun i h => subL i (subS i h))]
  unfold start beta
  grind

end FixGraph.Front.Replacement
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.binaryPrice
