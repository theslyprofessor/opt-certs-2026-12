/- Derived from OfferCharge.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760FlowBill
import LowTry1760BundleSafe
noncomputable section
open Classical
namespace FixGraph.Front.Replacement
open FixGraph.Front.Inversion
set_option maxHeartbeats 4500000
set_option maxRecDepth 60000

variable {V J Y : Type} [Space V] [Space J] [Space Y]
variable {G : Graph V} {P A Q : V → Prop} {B : V → V → Prop}
variable {T : J → Prop} {p : J → Y → Rat} {O : J → Y → V → Prop}
variable {r : Int}

def offered (O : J → Y → V → Prop) (k : J) (a : Y) (x : V) :=
  (I (O k a x):Rat)

def offerMean (O : J → Y → V → Prop) (p : J → Y → Rat) (k : J) :=
  Inversion.columns (allV Y) (p k) (offered O k)

def hazard (G : Graph V) (A : V → Prop) (f : V → Rat) :=
  rows (allV V) (fun x => f x*(I (∃ y, A y ∧ G.adj x y):Rat))

def offerCharge (G : Graph V) (P A : V → Prop) (B : V → V → Prop)
    (O : J → Y → V → Prop) (i j : J) (a b : Y) :=
  if i=j then 2*hazard G A (offered O i a)
  else channel G P B (offered O i a) (offered O j b)

def conflictScore (G : Graph V) (P A : V → Prop) (B : V → V → Prop)
    (T : J → Prop) (f : J → V → Rat) :=
  2*rows T (fun i => hazard G A (f i))+
  rows T (fun i => rows T (fun j => if i=j then 0 else flowCost G P B f i j))

omit [Space J] in
theorem hazardMean (G : Graph V) (A : V → Prop) (i : J)
    (O : J → Y → V → Prop) (p : J → Y → Rat) :
    meanRow (p i) (fun a => 2*hazard G A (offered O i a)) =
      2*hazard G A (offerMean O p i) := by
  have h : meanRow (p i) (fun a => hazard G A (offered O i a)) =
      hazard G A (offerMean O p i) := by
    unfold hazard
    rw [meanRows]
    apply qEq
    intro x _
    unfold offerMean Inversion.columns meanRow
    rw [←qRight]
    exact qEq fun a _ => (Rat.mul_assoc _ _ _).symm
  rw [←h]
  unfold meanRow
  rw [←qMul]
  apply qEq
  intro a _
  grind

omit [Space J] in
theorem channelMean (G : Graph V) (P : V → Prop) (B : V → V → Prop) (i j : J)
    (O : J → Y → V → Prop) (p : J → Y → Rat) :
    meanRow (p i) (fun a => meanRow (p j)
      (fun b => channel G P B (offered O i a) (offered O j b))) =
      flowCost G P B (offerMean O p) i j := by
  unfold meanRow flowCost offerMean
  rw [←channelLeft]
  apply qEq
  intro a _
  exact congrArg (fun c => p i a*c)
    (channelRight G P B (allV Y) (p j) (offered O j) (offered O i a))

theorem offerScore (G : Graph V) (P A : V → Prop) (B : V → V → Prop)
    (O : J → Y → V → Prop) (law : ∀ i, T i → BundleLaw (p i)) :
    bundleScore T p (offerCharge G P A B O) = conflictScore G P A B T (offerMean O p) := by
  let f := offerMean O p
  unfold bundleScore conflictScore
  rw [←qMul,←qAdd]
  apply qEq
  intro i h
  rw [weightedDrop h,weightedDrop h (fun j => if i=j then 0 else flowCost G P B f i j)]
  have off (j : J) (a : T j ∧ j≠i) :
      meanRow (p i) (fun x => meanRow (p j) (offerCharge G P A B O i j x)) =
      (if i=j then 0 else flowCost G P B f i j) := by
    unfold offerCharge
    simp only [if_neg (Ne.symm a.2)]
    exact channelMean G P B i j O p
  have on : meanRow (p i) (fun x => meanRow (p i) (offerCharge G P A B O i i x)) =
      2 * hazard G A (f i) := by
    unfold offerCharge
    simp only [if_true,meanConst (law i h)]
    exact hazardMean G A i O p
  rw [qEq (L:=fun j => T j ∧ j≠i) (fun j a => off j a),on,if_pos rfl]
  unfold f
  grind

end FixGraph.Front.Replacement
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.offerScore
