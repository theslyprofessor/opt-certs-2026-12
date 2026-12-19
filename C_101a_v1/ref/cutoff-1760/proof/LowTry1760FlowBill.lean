/- Derived from FlowBill.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760WeightedRows
noncomputable section
open Classical
namespace FixGraph.Front.Inversion
open FixGraph.Front.Replacement
set_option maxHeartbeats 4600000
set_option maxRecDepth 60000

variable {V J : Type} [Space V] [Space J]

def channel (G : Graph V) (P : V → Prop) (B : V → V → Prop) (p q : V → Rat) :=
  rows P (fun l => rows P (fun h => if l=h then 0 else
    rows (B l) (fun x => rows (B h) (fun y => p x*q y*(I (G.adj x y):Rat)))))

/-- Ordered conflict cost of two expanded origins. Simultaneous offers
for the same label lead to only one choice and cost no edge here. -/
def flowCost (G : Graph V) (P : V → Prop) (B : V → V → Prop)
    (f : J → V → Rat) (i j : J) := channel G P B (f i) (f j)

variable {G : Graph V} {P : V → Prop} {B : V → V → Prop}
variable {T : J → Prop} {f : J → V → Rat} {w : V → Rat}
variable {r : J → Rat} {R : Rat}

private theorem swapBills (S : J → Prop) (Y : V → Prop) (F : J → V → Rat) :
    rows S (fun i => rows Y (F i)) = rows Y (fun t => rows S (fun i => F i t)) := by
  change racc S (fun i => rows Y (F i)) Space.points =
    rows Y (fun t => racc S (fun i => F i t) Space.points)
  induction (Space.points (V:=J)) with
  | nil => simp [racc,qConst]
  | cons i rest ih => simp only [racc,ih,qAdd,qMul]

theorem spread (S : J → Prop) (Y : V → Prop) (r : J → Rat) (F : J → V → Rat) :
    rows S (fun i => r i * rows Y (F i)) =
      rows Y (fun t => rows S (fun i => r i*F i t)) := by
  rw [← swapBills S Y (fun i t => r i*F i t)]
  simp only [qMul]

def columns (T : J → Prop) (r : J → Rat) (f : J → V → Rat) :=
  fun x => rows T (fun i => r i*f i x)

theorem channelLeft (G : Graph V) (P : V → Prop) (B : V → V → Prop)
    (T : J → Prop) (r : J → Rat) (f : J → V → Rat) (p : V → Rat) :
    rows T (fun i => r i*channel G P B (f i) p) = channel G P B (columns T r f) p := by
  unfold channel
  rw [spread]
  apply qEq
  intro l _
  rw [spread]
  apply qEq
  intro h _
  by_cases e : l=h
  · simp only [if_pos e,Rat.mul_zero,qConst]
  simp only [if_neg e]
  rw [spread]
  apply qEq
  intro x _
  rw [spread]
  apply qEq
  intro y _
  unfold columns
  rw [←qRight,←qRight]
  apply qEq
  intro i _
  grind

theorem channelRight (G : Graph V) (P : V → Prop) (B : V → V → Prop)
    (T : J → Prop) (r : J → Rat) (f : J → V → Rat) (p : V → Rat) :
    rows T (fun i => r i*channel G P B p (f i)) = channel G P B p (columns T r f) := by
  unfold channel
  rw [spread]
  apply qEq
  intro l _
  rw [spread]
  apply qEq
  intro h _
  by_cases e : l=h
  · simp only [if_pos e,Rat.mul_zero,qConst]
  simp only [if_neg e]
  rw [spread]
  apply qEq
  intro x _
  rw [spread]
  apply qEq
  intro y _
  unfold columns
  rw [←qMul,←qRight]
  apply qEq
  intro i _
  grind

theorem flowTotal (G : Graph V) (P : V → Prop) (B : V → V → Prop)
    (T : J → Prop) (r : J → Rat) (f : J → V → Rat) :
    rows T (fun i => rows T (fun j => r i*r j*flowCost G P B f i j)) =
      channel G P B (columns T r f) (columns T r f) := by
  rw [←channelLeft]
  apply qEq
  intro i _
  rw [←channelRight,←qMul]
  apply qEq
  intro j _
  unfold flowCost
  grind

theorem channelPrice {p : V → Rat}
    (pn : ∀ x, 0 ≤ p x)
    (cap : ∀ l x, P l → B l x → p x ≤ w l*R) :
    channel G P B p p ≤ edgeBill G P B w * R * R := by
  unfold channel edgeBill
  rw [←qRight,←qRight]
  apply qMono
  intro l hl
  rw [←qRight,←qRight]
  apply qMono
  intro h hh
  by_cases e : l=h
  · simp only [hit,if_pos e,Rat.intCast_ofNat,Rat.mul_zero,Rat.zero_mul]
    exact Rat.le_refl
  rw [hit,if_neg e,if_neg e]
  rw [←qCast,←qMul,←qRight,←qRight]
  apply qMono
  intro x hx
  rw [deg,←qCast,←qMul,←qRight,←qRight]
  apply qMono
  intro y hy
  have t := Rat.mul_le_mul_of_nonneg_right (cap l x hl hx) (pn y)
  have u := Rat.mul_le_mul_of_nonneg_left (cap h y hh hy) (Rat.le_trans (pn x) (cap l x hl hx))
  have b := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans t u)
    (Rat.intCast_nonneg.mpr (nn (G.adj x y)))
  grind

theorem flowPrice
    (positive : ∀ i x, T i → 0 ≤ f i x)
    (pn : ∀ i, T i → 0 ≤ r i)
    (cap : ∀ l x, P l → B l x → rows T (fun i => r i*f i x) ≤ w l*R) :
    rows T (fun i => rows T (fun j => r i*r j*flowCost G P B f i j)) ≤
      edgeBill G P B w * R * R := by
  rw [flowTotal]
  refine channelPrice ?_ cap
  intro x
  exact qNonneg fun i hi => Rat.mul_nonneg (pn i hi) (positive i x hi)

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.flowTotal
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.flowPrice
