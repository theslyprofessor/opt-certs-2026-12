/- Derived from PivotEnergy.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowNewMass

noncomputable section
open Classical
namespace FixGraph.Front.Inversion
set_option maxHeartbeats 3200000

variable {V : Type} [Space V]
variable {G : Graph V} {W P : V → Prop}

/-- The graph can be the original enlargement or a graph on copies.
Restriction to W is important in both applications. -/
def home (G : Graph V) (W P : V → Prop) (i x : V) :=
  W x ∧ sole G P i x

def multi (G : Graph V) (W P : V → Prop) (x : V) :=
  W x ∧ 2 ≤ deg G P x

theorem alone {i x : V} (s : sole G P i x) : deg G P x ≤ 1 := by
  rw [degSize]
  apply szLeOne
  intro j k p q
  exact (s.2 j p.1 p.2).trans (s.2 k q.1 q.2).symm

theorem noSecond {i x : V} (pi : P i) (a : G.adj x i)
    (low : ¬2 ≤ deg G P x) : sole G P i x := by
  refine ⟨a,?_⟩
  intro j p b
  apply Classical.byContradiction
  intro no
  rw [degSize] at low
  exact low (size2 ⟨p,b⟩ ⟨pi,a⟩ no)

theorem privateMass (h : Best G W P) (x : V) :
    onS P (fun i => I (home G W P i x)) + I (multi G W P x) = I (W x) := by
  by_cases wx : W x
  · by_cases m : 2 ≤ deg G P x
    · have no (i : V) : ¬home G W P i x := fun p => by have := alone p.2; omega
      have zero (i : V) := neg (no i)
      simp only [zero,onConst,Int.mul_zero,Int.zero_add,pos wx,pos (show multi G W P x from ⟨wx,m⟩)]
    obtain ⟨i,pi,a⟩ := bestCovers h wx
    have s := noSecond pi a m
    have e : size (fun j => P j ∧ home G W P j x) = size (fun j => j=i) := by
      apply szEq
      intro j
      refine ⟨fun p => s.2 j p.1 p.2.2.1,?_⟩
      intro eqj
      subst j
      exact ⟨pi,wx,s⟩
    rw [onI,e,show size (fun j => j=i)=1 from sing i,
      neg (show ¬multi G W P x from fun p => m p.2),pos wx,Int.add_zero]
  · have no (i : V) : ¬home G W P i x := fun p => wx p.1
    have zero (i : V) := neg (no i)
    simp only [zero,onConst,Int.mul_zero,Int.zero_add,neg wx,
      neg (show ¬multi G W P x from fun p => wx p.1)]

theorem partSum (h : Best G W P) (f : V → Int) :
    onS W f = onS P (fun i => onS (home G W P i) f) + onS (multi G W P) f := by
  let b := fun i x => I (home G W P i x) * f x
  change sum (fun x => I (W x) * f x) = onS P (fun i => sum (b i)) +
    sum (fun x => I (multi G W P x) * f x)
  rw [onSum,←add]
  apply eq
  intro x
  have e := privateMass h x
  rw [←e,Int.add_mul]
  congr 1
  unfold onS
  rw [←mulR]
  apply eq
  intro i
  unfold b
  rw [Int.mul_assoc]

theorem partSize (h : Best G W P) :
    size W = onS P (fun i => size (home G W P i)) + size (multi G W P) := by
  simpa only [onConst,Int.mul_one] using partSum h (fun _ => 1)

theorem pivotDegree {i : V} (p : P i) :
    deg G W i = size (home G W P i) + onS (multi G W P) (fun y => I (G.adj y i)) := by
  rw [degSize,onI]
  apply cutSize
  intro y
  have symm : G.adj i y ↔ G.adj y i := ⟨G.sym,G.sym⟩
  rw [symm]
  by_cases m : 2 ≤ deg G P y
  · have no : ¬sole G P i y := fun s => by have := alone s; omega
    simp [multi,home,no,m,I]
  have b : sole G P i y ↔ G.adj y i := ⟨And.left,fun e => noSecond p e m⟩
  simp [multi,home,m,b,I]

def supportSize (G : Graph V) (W P : V → Prop) (y : V) :=
  onS P (fun i => size (home G W P i) * I (G.adj y i))

def supportLoss (G : Graph V) (W P : V → Prop) (y : V) :=
  onS P (fun i => size (misses G (home G W P i) y) * I (G.adj y i))

theorem privateLower (h : Best G W P) :
    onS P (fun i => size (home G W P i) * size (home G W P i)) +
    onS (multi G W P) (supportSize G W P) ≤
      onS P (fun i => onS (home G W P i) (deg G W)) := by
  let C := home G W P
  let Z := multi G W P
  have bound (i : V) (pi : P i) :
      size (C i)*size (C i) + onS Z (fun y => size (C i)*I (G.adj y i)) ≤
        onS (C i) (deg G W) := by
    have g : onS (C i) (fun _ => deg G W i) ≤ onS (C i) (deg G W) := by
      apply onMono
      intro y p
      exact (rowExchange h pi p.1 p.2).1
    rw [onConst,pivotDegree pi,Int.mul_add] at g
    rw [onMul]
    exact g
  have s := onMono bound
  rw [onAdd,onSwap P Z (fun i y => size (C i)*I (G.adj y i))] at s
  exact s

theorem otherLower (h : Best G W P) (y : V) :
    supportSize G W P y - supportLoss G W P y + deg G (multi G W P) y ≤ deg G W y := by
  let C := home G W P
  have b : supportSize G W P y - supportLoss G W P y ≤ onS P (fun i => deg G (C i) y) := by
    unfold supportSize supportLoss
    rw [←onSub]
    apply onMono
    intro i _
    have v := splitMissing G (C i) y
    by_cases a : G.adj y i
    · rw [pos a,Int.mul_one,Int.mul_one]
      unfold C at *
      omega
    · rw [neg a,Int.mul_zero,Int.mul_zero,Int.sub_self]
      exact dn _ _ _
  have d : deg G W y = onS P (fun i => deg G (C i) y) + deg G (multi G W P) y :=
    partSum h (fun x => I (G.adj y x))
  omega

/-- Unnormalized P1, including the previously discarded volume on Z.
Only the maximality and the full closed degree tie-break are needed. -/
theorem pivotEnergy (h : Best G W P) (r : Int) :
    onS P (fun i => (r-size (home G W P i))*(r-size (home G W P i))) +
    onS (multi G W P) (fun y => 2*supportSize G W P y - 2*r - supportLoss G W P y) +
    vol G (multi G W P) ≤ vol G W + size P*r*r - 2*r*size W := by
  let C := home G W P
  let Z := multi G W P
  have expand : onS P (fun i => (r-size (C i))*(r-size (C i))) =
      size P*(r*r) - 2*r*onS P (fun i => size (C i)) +
      onS P (fun i => size (C i)*size (C i)) := by
    rw [←onConst P,←onMul,←onSub,←onAdd]
    apply onEq
    intro i _
    grind
  have a := privateLower h
  have b : onS Z (fun y => supportSize G W P y - supportLoss G W P y + deg G Z y) ≤
      onS Z (deg G W) := onMono fun y _ => otherLower h y
  rw [onAdd,onSub] at b
  have c : vol G W = onS P (fun i => onS (C i) (deg G W)) + onS Z (deg G W) :=
    partSum h (deg G W)
  have d := partSize h
  change onS P (fun i => (r-size (C i))*(r-size (C i))) +
    onS Z (fun y => 2*supportSize G W P y - 2*r - supportLoss G W P y) +
    onS Z (deg G Z) ≤ vol G W + size P*r*r - 2*r*size W
  rw [expand,onSub,onSub,onMul,onConst,c,d]
  unfold C Z at *
  grind

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.pivotEnergy
