/- Derived from SlotColumns.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760SlotMass
noncomputable section
open Classical
namespace FixGraph.Front.Replacement
open FixGraph.Front.Inversion
set_option maxHeartbeats 5100000
set_option maxRecDepth 60000

variable {V U : Type} [Space V] [Space U] {G : Graph V}
variable {P Q A L H O T W skip : V → Prop} {B : V → V → Prop}
variable {m d : V → Int} {f : V × U → V} {r : Int}

variable {R ρ : Rat} {u w : V → Rat}
variable (s : Slots G P O W skip T B m d f)
variable (pr : 0 ≤ ρ) (unit : (num U:Rat)*ρ=R)
variable (ready : ∀ i, T i → 0 < slotMass G P O W A B f ρ i)
variable (rate : ∀ i, T i → 0 ≤ u i ∧ u i ≤ 1)
include s pr ready rate

theorem Slots.idleBill {l x : V} (ol : O l) (b : B l x) (mn : 0 ≤ m l) :
    rows T (fun i => u i*
      rawFlow (slotMass G P O W A B f ρ) (slotFlow G P O W A B f) i x) ≤
      (m l:Rat)*ρ := by
  have cap := Rat.intCast_le_intCast.mpr (s.idleCount ol b A mn)
  have lim := Rat.mul_le_mul_of_nonneg_right cap pr
  rw [←qCast,←qRight] at lim
  apply Rat.le_trans _ lim
  apply qMono
  intro i ti
  rw [slotFlowEq pr (ready i ti)]
  have n := Rat.mul_nonneg
    (Rat.intCast_nonneg.mpr (sz (supplies G P O W A B f i x))) pr
  have a := Rat.mul_le_mul_of_nonneg_right (rate i ti).2 n
  rw [Rat.one_mul] at a
  exact a

include unit in
theorem Slots.directBill {l x : V} (pl : P l) (b : B l x) (non : ¬O l)
    (nonneg : 0 ≤ w l) (direct : T l → u l ≤ w l) :
    rows T (fun i => u i*
      rawFlow (slotMass G P O W A B f ρ) (slotFlow G P O W A B f) i x) ≤
      w l*R := by
  have n : 0 ≤ R := by
    rw [←unit]
    exact Rat.mul_nonneg (Rat.intCast_nonneg.mpr (show 0 ≤ num U by
      rw [←allSize]
      exact sz _)) pr
  have h : rows T (fun i => u i*
      rawFlow (slotMass G P O W A B f ρ) (slotFlow G P O W A B f) i x) ≤
      rows T (fun i => (I (i=l):Rat)*(w l*R)) := by
    apply qMono
    intro i ti
    rw [slotFlowEq pr (ready i ti)]
    have c := Rat.intCast_le_intCast.mpr (s.directCount pl b non ti A)
    rw [Rat.intCast_mul] at c
    have a := Rat.mul_le_mul_of_nonneg_left (Rat.mul_le_mul_of_nonneg_right c pr) (rate i ti).1
    rw [Rat.mul_assoc (I (i=l):Rat),unit] at a
    apply Rat.le_trans a
    by_cases h : i=l
    · subst i
      rw [pos (show l=l from rfl),Rat.intCast_ofNat,Rat.one_mul,Rat.one_mul]
      exact Rat.mul_le_mul_of_nonneg_right (direct ti) n
    · rw [neg h,Rat.intCast_zero,Rat.zero_mul,Rat.mul_zero,Rat.zero_mul]
      exact Rat.le_refl
  apply Rat.le_trans h
  by_cases tl : T l
  · rw [weightedDelta tl (fun _ => w l*R)]
    exact Rat.le_refl
  · have z (i : V) (ti : T i) : (I (i=l):Rat)*(w l*R) = 0 := by
      rw [neg (show i≠l from fun eq => tl (eq ▸ ti)),Rat.intCast_zero,Rat.zero_mul]
    rw [qEq z,qConst,Rat.mul_zero]
    exact Rat.mul_nonneg nonneg n

include unit in
/-- Every actual scaled origin matrix satisfies the column condition
of flowPrice for any thinning dominated by the direct and idle weights. -/
theorem Slots.columnBill (nonneg : ∀ l, P l → 0 ≤ w l)
    (direct : ∀ i, T i → u i ≤ w i)
    (ordinary : ∀ i, O i → 0 ≤ m i ∧ (m i:Rat) ≤ (num U:Rat)*w i)
    (l x : V) (pl : P l) (b : B l x) :
    rows T (fun i => u i*
      rawFlow (slotMass G P O W A B f ρ) (slotFlow G P O W A B f) i x) ≤
      w l*R := by
  by_cases a : O l
  · obtain ⟨p,h⟩ := ordinary l a
    apply Rat.le_trans (s.idleBill pr ready rate a b p)
    have t := Rat.mul_le_mul_of_nonneg_right h pr
    rw [←unit]
    grind
  · exact s.directBill pr unit ready rate pl b a (nonneg l pl) (direct l)

end FixGraph.Front.Replacement
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.Slots.columnBill
