/- Derived from DiscountCore.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760LightCredit
import LowTry1760StopW

/-! The discounted branch retains the improvement from occupied
    assignment places, including the one-unit rounding loss. -/
noncomputable section
open Classical FixGraph.Front.Inversion FixGraph.Front.Replacement
namespace FixGraph.Front.Extension
set_option maxHeartbeats 4200000

theorem floorMass {D k : Int} {ρ e u v P s : Rat}
    (pρ : 0 ≤ ρ) (ep : ρ ≤ e) (ps : 0 < s) (us : s ≤ 1)
    (eq : P*s = 1) (places : Places D k s)
    (x : u=(D:Rat)*ρ) (y : v=(k:Rat)*ρ) :
    u ≤ v ∧ v ≤ u*P ∧ (P-1)*u-e ≤ v-u := by
  have lo := Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr (places.lower us)) pρ
  have hi := Rat.mul_le_mul_of_nonneg_right places.fits pρ
  have near := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt places.full) pρ
  have ps' := congrArg (fun z => u*z) eq
  have sρ := Rat.mul_le_mul_of_nonneg_right ep (Rat.le_of_lt ps)
  rw [←x] at lo near
  rw [←y] at lo
  have g : v*s ≤ u := by rw [x,y]; grind
  refine ⟨lo,Rat.le_of_mul_le_mul_right ?_ ps,Rat.le_of_mul_le_mul_right ?_ ps⟩
  · grind
  · have l : u ≤ v*s+e*s := by rw [y]; grind
    grind

theorem surplusDeduction {ρ e q a P u v x w V c R : Rat}
    (ep : ρ ≤ e) (pp : 1 ≤ P) (pc : 0 ≤ c)
    (low : w ≤ x) (high : x ≤ V) (uw : 0 ≤ u) (ua : u ≤ a)
    (uv : u ≤ v) (va : v ≤ u*P) (vb : (P-1)*u-e ≤ v-u)
    (slopeBudget : c ≤ 1-e-V-P*a-q) (slope : c*(P-1) ≤ w)
    (funds : R ≤ 2*v*x+v*v-2*(1-ρ)*(v-u)) :
    R+2*q*(v-u) ≤ 2*a*x+a*a-2*c*max 0 (a*(P-1)-e) := by
  have nn : 0 ≤ v-u := by grind
  have da : 0 ≤ a-u := by grind
  have uc := Rat.mul_nonneg da (show 0 ≤ P-1 by grind)
  have uu := Rat.mul_nonneg da (show 0 ≤ a+u by grind)
  have bound := Rat.mul_le_mul_of_nonneg_right ua (show 0 ≤ P by grind)
  have h := Rat.mul_nonneg nn (show 0 ≤ 2*(1-ρ-x-q-c)-v-u by grind)
  have cut : max 0 (a*(P-1)-e) ≤ v-u+(a-u)*(P-1) := by
    change (if 0 ≤ a*(P-1)-e then a*(P-1)-e else 0) ≤ v-u+(a-u)*(P-1)
    split <;> grind
  have saved := Rat.mul_le_mul_of_nonneg_left cut pc
  have mono := Rat.mul_nonneg da (show 0 ≤ x-c*(P-1) by grind)
  grind

theorem discountGuard {q a x t l H : Rat}
    (start : 2*a*t+a*a/2 < q*(t-q/2-l)+H)
    {u : Rat} (next : a*(x-2*t) ≤ q*(u-t)) :
    2*a*x+a*a-2*H ≤ 2*q*(u-l-q/2) := by grind

variable {V : Type} [Space V] {G : Graph V} {P C A B : V → Prop}
variable {ρ u v t : Rat}

theorem actualReserve (pρ : 0 ≤ ρ) (row : clique G C)
    (cut : ∀ x, I (B x)=I (C x)+I (A x))
    (mass : (size C:Rat)*ρ=1-u) (added : (size A:Rat)*ρ=v)
    (cap : ∀ x, A x → missed G C ρ x ≤ t) :
    (size B:Rat)*ρ=1+(v-u) ∧ slack2 G B ρ ≤ 2*v*t+v*v-2*(1-ρ)*(v-u) := by
  have f := enlargedCost pρ row cut cap
  rw [added] at f
  have sizeB : (size B:Rat)*ρ=1+(v-u) := by
    rw [cutSize cut,Rat.intCast_add]
    grind
  refine ⟨sizeB,?_⟩
  rw [slack2,sizeB]
  grind

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.floorMass
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.surplusDeduction
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.actualReserve
