/- Derived from FlowLayers.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760FlowBill
import LowTry1760TierTransfer
noncomputable section
open Classical Private617
namespace FixGraph.Front.Inversion
open FixGraph.Front.Replacement
set_option maxHeartbeats 5500000
set_option maxRecDepth 60000

variable {J V : Type} [Space J] [Space V]
variable {G : Graph V} {P : V → Prop} {B : V → V → Prop}
variable {S T : J → Prop} {m r : J → Rat}
variable {d p a : Rat} {F : J → J → Rat}

def tollAt (T : J → Prop) (F c : J → J → Rat) :=
  rows T (fun i => rows T (fun j => c i j * F i j))/2

def ordinaryAt (S : J → Prop) (d : Rat) (m : J → Rat) (i j : J) :=
  if i=j ∨ S i ∨ S j then 0 else d*(1/(m i*m j))

def specialAt (S : J → Prop) (d : Rat) (m : J → Rat) (i j : J) :=
  if i=j then 0 else if S i then (if S j then 0 else d*(1/m j))
    else if S j then d*(1/m i) else 0

def pairAt (S : J → Prop) (i j : J) :=
  if i≠j ∧ S i ∧ S j then (1:Rat) else 0

structure OriginPrice (T S : J → Prop) (m r : J → Rat) (p d a : Rat) : Prop where
  nn : ∀ i, T i → 0 ≤ r i
  special : ∀ i, T i → S i → r i=a
  single : ∀ i, T i → ¬ S i → d*(1/m i) ≤ r i
  pair : ∀ i j, T i → T j → ¬ S i → ¬ S j → i≠j → p*(d*(1/(m i*m j))) ≤ r i*r j

omit [Space J] in
theorem OriginPrice.point (h : OriginPrice T S m r p d a) {i j : J} (hi : T i) (hj : T j) :
    p*ordinaryAt S d m i j+a*specialAt S d m i j+sq a*pairAt S i j ≤ r i*r j := by
  have x := h.nn i hi
  have y := h.nn j hj
  unfold ordinaryAt specialAt pairAt sq
  by_cases ij : i=j
  · have := Rat.mul_nonneg x y
    rw [if_pos (show i=j ∨ S i ∨ S j from Or.inl ij),if_pos ij,
        if_neg (show ¬(i≠j ∧ S i ∧ S j) by grind)]
    grind
  by_cases u : S i
  · have b := h.special i hi u
    rw [if_pos (show i=j ∨ S i ∨ S j by grind),if_neg ij,if_pos u]
    by_cases v : S j
    · have c := h.special j hj v
      rw [if_pos v,if_pos (And.intro ij (And.intro u v)),b,c]
      grind
    · have k := Rat.mul_le_mul_of_nonneg_left (h.single j hj v) x
      rw [if_neg v,if_neg (show ¬(i≠j ∧ S i ∧ S j) by grind),←b,
          Rat.mul_zero,Rat.zero_add,Rat.mul_zero,Rat.add_zero]
      exact k
  · by_cases v : S j
    · have b := h.special j hj v
      have k := Rat.mul_le_mul_of_nonneg_right (h.single i hi u) y
      rw [if_pos (show i=j ∨ S i ∨ S j by grind),if_neg ij,if_neg u,if_pos v,
          if_neg (show ¬(i≠j ∧ S i ∧ S j) by grind),←b,Rat.mul_zero,Rat.zero_add,
          Rat.mul_zero,Rat.add_zero,Rat.mul_comm (r j)]
      exact k
    · rw [if_neg (show ¬(i=j ∨ S i ∨ S j) by grind),if_neg ij,if_neg u,
          if_neg v,if_neg (show ¬(i≠j ∧ S i ∧ S j) by grind),Rat.mul_zero,Rat.mul_zero,
          Rat.add_zero,Rat.add_zero]
      exact h.pair i j hi hj u v ij

omit [Space J] in
theorem flowNN {f : J → V → Rat}
    (pf : ∀ i x, T i → 0 ≤ f i x) {i j : J} (hi : T i) (hj : T j) :
    0 ≤ flowCost G P B f i j := by
  unfold flowCost channel
  apply qNonneg
  intro l _
  apply qNonneg
  intro k _
  split
  · exact Rat.le_refl
  apply qNonneg
  intro x _
  apply qNonneg
  intro y _
  exact Rat.mul_nonneg (Rat.mul_nonneg (pf i x hi) (pf j y hj))
    (Rat.intCast_nonneg.mpr (nn _))

theorem OriginPrice.bill (h : OriginPrice T S m r p d a)
    (nn : ∀ i j, T i → T j → 0 ≤ F i j) :
    p*tollAt T F (ordinaryAt S d m) + a*tollAt T F (specialAt S d m) +
       sq a*tollAt T F (pairAt S) ≤ rows T (fun i => rows T (fun j => r i*r j*F i j))/2 := by
  have e : p*rows T (fun i => rows T (fun j => ordinaryAt S d m i j * F i j)) +
      a*rows T (fun i => rows T (fun j => specialAt S d m i j * F i j)) +
      sq a*rows T (fun i => rows T (fun j => pairAt S i j * F i j)) ≤
      rows T (fun i => rows T (fun j => r i*r j*F i j)) := by
    rw [←qMul,←qMul,←qMul,←qAdd,←qAdd]
    apply qMono
    intro i hi
    rw [←qMul,←qMul,←qMul,←qAdd,←qAdd]
    apply qMono
    intro j hj
    have := Rat.mul_le_mul_of_nonneg_right (h.point hi hj) (nn i j hi hj)
    grind
  have q (v : Rat) : v/2*2=v := Rat.div_mul_cancel (by grind)
  apply canR (show (0:Rat)<2 by grind)
  unfold tollAt
  have e₁ := congrArg (fun y => p*y) (q (rows T (fun i => rows T (fun j => ordinaryAt S d m i j*F i j))))
  have e₂ := congrArg (fun y => a*y) (q (rows T (fun i => rows T (fun j => specialAt S d m i j*F i j))))
  have e₃ := congrArg (fun y => sq a*y) (q (rows T (fun i => rows T (fun j => pairAt S i j*F i j))))
  rw [q]
  grind

theorem OriginPrice.cover {f : J → V → Rat} {w : V → Rat} {R : Rat}
    (h : OriginPrice T S m r p d a)
    (pf : ∀ i x, T i → 0 ≤ f i x)
    (cap : ∀ l x, P l → B l x → rows T (fun i => r i*f i x) ≤ w l*R) :
    let N := flowCost G P B f
    p*tollAt T N (ordinaryAt S d m) + a*tollAt T N (specialAt S d m) +
       sq a*tollAt T N (pairAt S) ≤ edgeBill G P B w * R * R / 2 := by
  intro N
  have pos : ∀ i j, T i → T j → 0 ≤ N i j := fun _ _ => flowNN pf
  refine Rat.le_trans (h.bill pos) ?_
  apply canR (show (0:Rat)<2 by grind)
  rw [Rat.div_mul_cancel (by grind),Rat.div_mul_cancel (by grind)]
  exact flowPrice pf h.nn cap

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.OriginPrice.bill
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.OriginPrice.cover
