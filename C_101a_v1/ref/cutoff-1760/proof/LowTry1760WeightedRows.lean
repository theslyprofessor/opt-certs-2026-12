/- Derived from WeightedRows.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760UnionCaps
import LowNewArithmetic
noncomputable section
open Classical Private617
namespace FixGraph.Front.Replacement
open FixGraph.Front.Inversion
set_option maxHeartbeats 4400000
set_option maxRecDepth 60000

variable {V J : Type} [Space V] [Space J]
variable {G : Graph V} {X : V → Prop} {T S : J → Prop}
variable {B : J → V → Prop} {r : Int} {R : Rat}

theorem weightedCut {A D : J → Prop}
    (h : ∀ i, I (T i) = I (A i) + I (D i)) (f : J → Rat) :
    rows T f = rows A f + rows D f := by
  unfold rows
  induction (Space.points (V:=J)) with
  | nil => simp [racc,Rat.zero_add]
  | cons i l ih =>
    simp only [racc,ih,h,Rat.intCast_add]
    grind

theorem weightedOne (i : J) (f : J → Rat) :
    rows (fun j => j=i) f = f i := by
  have s : size (fun j => j=i) = 1 := sing i
  rw [qEq (L:=fun j => j=i) (f:=f) (g:=fun _ => f i) (fun j p => by rw [p]),
      qConst,s]
  simp

theorem weightedDrop {i : J} (a : T i) (f : J → Rat) :
    rows T f = rows (fun j => T j ∧ j≠i) f + f i := by
  rw [weightedCut (dropPoint T i a),weightedOne]

theorem weightedDelta {i : J} (a : T i) (f : J → Rat) :
    rows T (fun j => (I (j=i):Rat) * f j) = f i := by
  rw [←qRestrict (L:=T) (S:=fun j => j=i) (fun j p => p.symm ▸ a),weightedOne]

def edgeBill (G : Graph V) (T : J → Prop) (B : J → V → Prop) (w : J → Rat) :=
  rows T (fun i => rows T (fun j => w i * w j * (hit G B i j:Rat)))

def slackRow (B : J → V → Prop) (r : Int) (R : Rat) (w : J → Rat) (i : J) :=
  w i * (gapAt B r i:Rat) * R

theorem weightedOff (unit : (r:Rat)*R=1) (T : J → Prop)
    (B : J → V → Prop) (w : J → Rat) :
    rows T (fun i => rows T (fun j => w i * w j * (offGain B r i j:Rat))) * R * R =
      sq (rows T (slackRow B r R w)) - rows T (fun i => sq (slackRow B r R w i)) +
        R*(sq (rows T w) - rows T (fun i => sq (w i))) := by
  let z := slackRow B r R w
  have h (i : J) (a : T i) :
      rows T (fun j => w i * w j * (offGain B r i j:Rat)) * R * R =
      rows T z * z i + R * rows T w * w i - (sq (z i) + R * sq (w i)) := by
    have h₁ (j : J) : w i*w j*(offGain B r i j:Rat)*R*R =
        z j*z i + R*w j*w i - (I (j=i):Rat)*(sq (z i) + R * sq (w i)) := by
      by_cases p : j=i
      · subst j
        rw [offGain,pos (show i=i from rfl),Int.one_mul,Int.sub_self,
          Rat.intCast_zero,Rat.intCast_ofNat]
        unfold sq
        grind
      · simp only [offGain,neg p,Int.zero_mul,Int.sub_zero,
          Rat.intCast_add,Rat.intCast_mul,Rat.intCast_zero,z,slackRow]
        have h₂ := congrArg (fun c : Rat => w i*w j*R*c) unit
        grind
    rw [←qRight,←qRight,qEq (fun j _ => h₁ j),qSub,qAdd,qRight,qRight,qMul,
      weightedDelta a (fun _ => sq (z i)+R*sq (w i))]
  rw [←qRight,←qRight,qEq h,qSub,qAdd,qMul,qMul,qAdd,qMul]
  unfold sq
  change rows T z * rows T z + R * rows T w * rows T w -
    (rows T (fun i => z i * z i) + R * rows T (fun i => w i*w i)) = _
  unfold z
  grind

theorem edgeBillRaw (t : Tangents G r) (hr : 0 ≤ r)
    (disjoint : ∀ i j x, T i → T j → B i x → B j x → i = j)
    (count : size T ≤ r) (w : J → Rat) (weights : ∀ i, T i → 0 ≤ w i ∧ w i ≤ 1) :
    edgeBill G T B w ≤ (debtIn G T B:Rat) +
      rows T (fun i => rows T (fun j => w i * w j * (offGain B r i j:Rat))) := by
  have p := unionCap t hr disjoint count w weights
  have linear : -(debtIn G T B:Rat) ≤ rows T (fun i => w i * ((0-debt G (B i):Int):Rat)) := by
    unfold debtIn
    have a : ∀ y:Rat, -y = rows T (fun _ => 0)-y := by
      intro y
      rw [qConst,Rat.mul_zero]
      grind
    rw [←qCast,a,←qSub]
    apply qMono
    intro i a
    have d : 0 ≤ debt G (B i) := by
      rw [debtSum]
      exact nonneg fun _ => Int.mul_nonneg (nn _) (sz _)
    have k := Rat.mul_le_mul_of_nonneg_right (weights i a).2
      (show (0:Rat) ≤ (debt G (B i):Rat) by simpa using Rat.intCast_le_intCast.mpr d)
    rw [Rat.intCast_sub,Rat.intCast_zero]
    grind
  have l (i : J) :
      rows T (fun j => w i*w j*((hit G B i j - offGain B r i j:Int):Rat)) =
      rows T (fun j => w i*w j*(hit G B i j:Rat)) -
      rows T (fun j => w i*w j*(offGain B r i j:Rat)) := by
    rw [←qSub]
    apply qEq
    intro j _
    rw [Rat.intCast_sub]
    grind
  unfold multi at p
  rw [qEq (fun i _ => l i),qSub] at p
  unfold edgeBill
  grind

theorem rowSqNN (x : Rat) : 0 ≤ x*x := by
  by_cases p : 0 ≤ x
  · exact Rat.mul_nonneg p p
  · have h := Rat.mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -x by grind)
    grind

/-- Ordered crossing mass of any disjoint partition. The two diagonal
subtractions retain the one-factor probability for each internal debt. -/
theorem weightedUnion (t : Tangents G r) (hr : 0 ≤ r) (unit : (r:Rat)*R=1)
    (disjoint : ∀ i j x, T i → T j → B i x → B j x → i = j)
    (count : size T ≤ r) (w : J → Rat) (weights : ∀ i, T i → 0 ≤ w i ∧ w i ≤ 1) :
    edgeBill G T B w * R * R ≤ (debtIn G T B:Rat) * R * R +
      (sq (rows T (slackRow B r R w)) - rows T (fun i => sq (slackRow B r R w i))) +
        R*(sq (rows T w) - rows T (fun i => sq (w i))) := by
  have h := Rat.mul_le_mul_of_nonneg_right (edgeBillRaw t hr disjoint count w weights)
    (rowSqNN R)
  have a := weightedOff unit T B w
  grind

end FixGraph.Front.Replacement

set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.weightedUnion
