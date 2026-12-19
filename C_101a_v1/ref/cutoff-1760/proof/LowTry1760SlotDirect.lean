/- Derived from SlotDirect.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760FlowPair
noncomputable section
open Classical Private617
namespace FixGraph.Front.Inversion
open Replacement
set_option maxHeartbeats 5600000
set_option maxRecDepth 62000

variable {V : Type} [Space V] {G : Graph V}
variable {T S P : V → Prop} {H F : V → V → Rat} {B : V → V → Prop}
variable {m w : V → Rat} {d E C Z g y a b c R : Rat}

omit [Space V] in
/-- For actual denominators, having the individual floor and the
joint two-label floor suffices to use the larger direct price E. -/
theorem directOrigin (pd : 0 < d)
    (lo : ∀ i, T i → ¬S i → d ≤ m i)
    (joint : ∀ i j, T i → T j → ¬S i → ¬S j → i≠j → d+E ≤ m i+m j) :
    OriginPrice T S m (fun _ => 1) E d 1 := by
  refine ⟨fun _ _ => by grind,fun _ _ _ => rfl,?_,?_⟩
  · intro i ti si
    have q := lo i ti si
    apply canR (show 0 < m i by grind)
    rw [Rat.mul_assoc,Rat.div_mul_cancel (by grind)]
    grind
  intro i j ti tj si sj ne
  have h := lo i ti si
  have k := lo j tj sj
  have l := joint i j ti tj si sj ne
  have p := Rat.mul_nonneg (show 0 ≤ m i-d by grind) (show 0 ≤ m j-d by grind)
  have q := Rat.mul_le_mul_of_nonneg_left l (Rat.le_of_lt pd)
  have pm := Rat.mul_pos (show 0 < m i by grind) (show 0 < m j by grind)
  apply canR pm
  rw [Rat.mul_assoc E,Rat.mul_assoc d,Rat.div_mul_cancel (by grind)]
  grind

theorem ordinaryNonneg (pd : 0 < d)
    (lo : ∀ i, T i → ¬S i → d ≤ m i)
    (nn : ∀ i j, T i → T j → 0 ≤ F i j) :
    0 ≤ tollAt T F (ordinaryAt S d m) := by
  rw [tollAt,Rat.div_def]
  apply Rat.mul_nonneg _ (by decide +kernel)
  apply qNonneg
  intro i ti
  apply qNonneg
  intro j tj
  apply Rat.mul_nonneg _ (nn i j ti tj)
  unfold ordinaryAt
  split
  · exact Rat.le_refl
  · rename_i n
    have a := lo i ti (by grind)
    have b := lo j tj (by grind)
    rw [Rat.div_def,Rat.one_mul]
    exact Rat.le_of_lt (Rat.mul_pos pd (Rat.inv_pos.mpr
      (Rat.mul_pos (show 0 < m i by grind) (show 0 < m j by grind))))

theorem directBill (pd : 0 < d) (pe : 0 < E) (py : 0 < y)
    (pa : 0 ≤ a) (pb : 0 ≤ b ∧ b ≤ Z) (pc : 0 ≤ c ∧ c ≤ g)
    (bill : E*a+b+c ≤ C) :
    a+(1/y)*b+(d/sq y)*c ≤ (C-min C Z)/E+min C Z/min y E+d*g/sq y := by
  have q := Rat.mul_nonneg (Rat.le_of_lt pe) pa
  have h := directPrice pe py pb.1 (leMinCaps (show b ≤ C by grind) pb.2)
    (A:=a) (T:=C) (by grind)
  have i : 0 < sq y := Rat.mul_pos py py
  have u := Rat.mul_le_mul_of_nonneg_left pc.2
    (Rat.le_of_lt (Rat.mul_pos pd (Rat.inv_pos.mpr i)))
  rw [Rat.div_def d,Rat.div_def (d*g)]
  grind

theorem directFlow (pd : 0 < d) (pe : 0 < E) (py : 0 < y)
    (lo : ∀ i, T i → ¬S i → d ≤ m i)
    (joint : ∀ i j, T i → T j → ¬S i → ¬S j → i≠j → d+E ≤ m i+m j)
    (nn : ∀ i x, T i → 0 ≤ F i x)
    (col : ∀ l x, P l → B l x → rows T (fun i => 1*F i x) ≤ w l*R)
    (cap : edgeBill G P B w*R*R/2 ≤ C)
    (single :
      let b := tollAt T (flowCost G P B F) (specialAt S d m)
      0 ≤ b ∧ b ≤ Z)
    (pair :
      let c := tollAt T (flowCost G P B F) (pairAt S)
      0 ≤ c ∧ c ≤ g) :
    scaledTerms T S m d y (flowCost G P B F) ≤
      (C-min C Z)/E + min C Z/min y E + d*g/sq y := by
  have e := (directOrigin pd lo joint).cover (G:=G) nn col
  dsimp only [sq] at e
  simp only [Rat.one_mul] at e
  exact directBill pd pe py (ordinaryNonneg pd lo (fun _ _ => flowNN nn))
    single pair (Rat.le_trans e cap)

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.directOrigin
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.directFlow
