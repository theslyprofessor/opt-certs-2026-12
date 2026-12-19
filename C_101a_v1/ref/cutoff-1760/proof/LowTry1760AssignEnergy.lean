/- Derived from AssignEnergy.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760PivotEnergy
import LowNewOwners

noncomputable section
open Classical
namespace FixGraph.Front.Inversion
set_option maxHeartbeats 3200000

variable {V : Type} [Space V]
variable {G : Graph V} {W P : V → Prop} {f : V → V}

def extraAt (G : Graph V) (W P : V → Prop) (f : V → V) (i y : V) :=
  multi G W P y ∧ f y=i

def blockAt (G : Graph V) (W P : V → Prop) (f : V → V) (i y : V) :=
  home G W P i y ∨ extraAt G W P f i y

def minWidth (G : Graph V) (W P : V → Prop) (y i : V) :=
  size (misses G (home G W P i) y)

def Chooses (G : Graph V) (W P : V → Prop) (f : V → V) :=
  ∀ y, multi G W P y → P (f y) ∧ G.adj y (f y) ∧
    ∀ i, P i → G.adj y i → minWidth G W P y (f y) ≤ minWidth G W P y i

theorem chooseSmallest (h : Best G W P) : ∃ f, Chooses G W P f := by
  have pick (y : V) : ∃ j, multi G W P y → P j ∧ G.adj y j ∧
      ∀ i, P i → G.adj y i → minWidth G W P y j ≤ minWidth G W P y i := by
    by_cases m : multi G W P y
    · obtain ⟨j,⟨p,t⟩,u⟩ := minOn (P:=fun i => P i ∧ G.adj y i)
        (minWidth G W P y) (bestCovers h m.1)
      exact ⟨j,fun _ => ⟨p,t,fun _ a b => u _ ⟨a,b⟩⟩⟩
    · exact ⟨y,fun e => False.elim (m e)⟩
  exact ⟨fun y => choose (pick y),fun y => choose_spec (pick y)⟩

theorem extraSum (c : Chooses G W P f) (g : V → V → Int) :
    onS P (fun i => onS (extraAt G W P f i) (g i)) =
      onS (multi G W P) (fun y => g (f y) y) := by
  let Z := multi G W P
  have q (i : V) : onS (extraAt G W P f i) (g i) =
      onS Z (fun y => I (i=f y) * g i y) := by
    apply eq
    intro y
    by_cases e : i=f y
    · subst i
      simp [Z,extraAt,I]
    · simp [Z,extraAt,I,e,Ne.symm e]
  rw [onEq (fun i _ => q i),onSwap P Z (fun i y => I (i=f y)*g i y)]
  apply onEq
  intro y py
  let u := fun i => I (P i)*g i y
  have a : onS P (fun i => I (i=f y) * g i y) = onS (fun i => i=f y) u := by
    apply eq
    intro i
    unfold u
    grind
  rw [a,onOne]
  unfold u
  rw [pos (c y py).1,Int.one_mul]

theorem blockSplit (h : Best G W P) (c : Chooses G W P f) (g : V → Int) :
    onS W g = onS P (fun i => onS (blockAt G W P f i) g) := by
  have b (i : V) : onS (blockAt G W P f i) g =
      onS (home G W P i) g + onS (extraAt G W P f i) g := by
    apply cut
    apply unionCut
    intro x hx a
    have := alone hx.2
    have := a.1.2
    omega
  rw [partSum h,onEq (f:=fun i => onS (blockAt G W P f i) g) (fun i _ => b i),onAdd,
    extraSum c (fun _ => g)]

/-- Exact budget before optimizing partitions. The full closed volume
on Z is available here and again in pivotEnergy. -/
theorem assignmentCost (h : Best G W P) (c : Chooses G W P f) :
    let Z := multi G W P
    onS P (fun i => debt G (blockAt G W P f i)) ≤
      2*onS Z (fun y => minWidth G W P y (f y)) + size Z * size Z - vol G Z := by
  intro Z
  let U := home G W P
  let T := extraAt G W P f
  let M := fun i y => minWidth G W P y i
  let N := fun (_ : V) y => size (misses G Z y)
  have bound (i : V) (pi : P i) :
      debt G (blockAt G W P f i) ≤ 2*onS (T i) (M i) + onS (T i) (N i) := by
    have split : ∀ y, I (blockAt G W P f i y) = I (U i y) + I (T i y) := by
      apply unionCut
      intro y p a
      have q := alone p.2
      have b := a.1.2
      omega
    have cliqueI : clique G (U i) := by
      intro x y p q
      exact (rowExchange h pi p.1 p.2).2 y q.1 q.2
    have emptyI : debt G (U i) = 0 := by rw [debt,cliqueVol cliqueI,Int.sub_self]
    have extra : debt G (T i) ≤ onS (T i) (N i) := by
      rw [debtSum]
      apply onMono
      intro x _
      apply sizeMono
      intro y b
      exact ⟨b.1.1,b.2⟩
    rw [debtCut split,emptyI,Int.zero_add]
    change 2*onS (T i) (M i)+debt G (T i) ≤ _
    omega
  have e := onMono bound
  rw [onAdd,onMul,extraSum c M,extraSum c N] at e
  change onS P (fun i => debt G (blockAt G W P f i)) ≤
      2*onS Z (fun y => minWidth G W P y (f y)) + onS Z (fun y => size (misses G Z y)) at e
  rw [←debtSum,debt] at e
  omega

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.chooseSmallest
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.blockSplit
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.assignmentCost
