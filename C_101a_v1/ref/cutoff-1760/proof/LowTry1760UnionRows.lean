/- Derived from UnionRows.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760AffineVolume
noncomputable section
open Classical
namespace FixGraph.Front.Replacement
set_option maxHeartbeats 3600000
set_option maxRecDepth 60000

variable {V : Type} [Space V]
variable {G : Graph V} {W P L S : V → Prop} {r k : Int}

def group (G : Graph V) (P W S : V → Prop) (x : V) :=
  W x ∨ ∃ i, S i ∧ sole G P i x

def bDef (G : Graph V) (P : V → Prop) (r : Int) (i : V) :=
  r - size (sole G P i)

def gRow (G : Graph V) (P W : V → Prop) (i : V) :=
  onS (sole G P i) (deg G W)

def eRow (G : Graph V) (P : V → Prop) (i j : V) :=
  onS (sole G P i) (deg G (sole G P j))

theorem groupIndicator (heavy : HasHeavy G P L W)
    (subL : ∀ i, L i → P i) (subS : ∀ i, S i → L i) (x : V) :
    I (group G P W S x) = I (W x) + onS S (fun i => I (sole G P i x)) := by
  rw [onI]
  by_cases p : ∃ i, S i ∧ sole G P i x
  · have no : ¬W x := by
      intro w
      obtain ⟨i,e,s⟩ := p
      obtain ⟨h,hp,n,a⟩ := heavy x w
      have eqn := s.2 h hp a
      exact n (eqn.symm ▸ subS i e)
    rw [pos (show group G P W S x from Or.inr p),neg no,Int.zero_add]
    obtain ⟨i,e,s⟩ := p
    have l : 1 ≤ size (fun j => S j ∧ sole G P j x) := notEmpty (x:=i) ⟨e,s⟩
    have u : size (fun j => S j ∧ sole G P j x) ≤ 1 :=
      szLeOne fun j h a b => b.2.2 j (subL j (subS j a.1)) a.2.1
    omega
  · have no (i : V) : ¬(S i ∧ sole G P i x) := fun h => p ⟨i,h⟩
    have z : size (fun i => S i ∧ sole G P i x) = 0 := by
      unfold size
      rw [eq (fun i => neg (no i)),const,Int.mul_zero]
    rw [z,Int.add_zero]
    simp only [group,p,or_false]

theorem groupSum (heavy : HasHeavy G P L W)
    (subL : ∀ i, L i → P i) (subS : ∀ i, S i → L i) (f : V → Int) :
    onS (group G P W S) f =
      onS W f + onS S (fun i => onS (sole G P i) f) := by
  have e : onS S (fun i => onS (sole G P i) f) =
      sum (fun x => onS S (fun i => I (sole G P i x) * f x)) :=
    onSum S (fun i x => I (sole G P i x) * f x)
  rw [e]
  unfold onS
  rw [←add]
  apply eq
  intro x
  rw [groupIndicator heavy subL subS,Int.add_mul]
  unfold onS
  simp only [← Int.mul_assoc,mulR]

theorem groupSize (heavy : HasHeavy G P L W)
    (subL : ∀ i, L i → P i) (subS : ∀ i, S i → L i) (r : Int) :
    size (group G P W S) = size W + size S*r - onS S (bDef G P r) := by
  have e := groupSum heavy subL subS (fun _ => 1)
  simp only [onConst,Int.mul_one] at e
  unfold bDef
  rw [onSub,onConst]
  omega

theorem groupVol (heavy : HasHeavy G P L W)
    (subL : ∀ i, L i → P i) (subS : ∀ i, S i → L i) :
    vol G (group G P W S) = vol G W + 2*onS S (gRow G P W) +
      onS S (fun i => onS S (eRow G P i)) := by
  let X := group G P W S
  have one (A : V → Prop) : onS A (deg G X) =
      onS A (deg G W) + onS S (fun i => onS A (deg G (sole G P i))) := by
    unfold X
    rw [cross,groupSum heavy subL subS,cross G W A]
    have h : onS S (fun i => onS (sole G P i) (deg G A)) =
        onS S (fun i => onS A (deg G (sole G P i))) :=
      onEq fun i _ => cross G _ _
    rw [h]
  have base : onS W (deg G X) = vol G W + onS S (gRow G P W) := by
    rw [one]
    have h : onS S (fun i => onS W (deg G (sole G P i))) = onS S (gRow G P W) :=
      onEq fun i _ => cross G _ _
    change onS W (deg G W) + _ = onS W (deg G W) + _
    rw [h]
  have other : onS S (fun i => onS (sole G P i) (deg G X)) =
      onS S (gRow G P W) + onS S (fun i => onS S (eRow G P i)) := by
    rw [←onAdd]
    apply onEq
    intro i _
    exact one _
  have e : vol G X = onS W (deg G X) + onS S (fun i => onS (sole G P i) (deg G X)) :=
    groupSum heavy subL subS (deg G X)
  rw [base,other] at e
  change vol G X = _
  omega

end FixGraph.Front.Replacement
