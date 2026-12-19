/- Derived from NormPrice.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760ScalePrice
import LowTry1760CapBasics
noncomputable section
open Classical Private617
namespace FixGraph.Front.Replacement
set_option maxHeartbeats 3400000
set_option maxRecDepth 60000

variable {V : Type} [Space V]
variable {G : Graph V} {P L W : V → Prop} {r k : Int}

theorem squareEnds {d y A : Rat} (a : 0 ≤ y) (b : y ≤ A) :
    sq (d-y) ≤ max (sq d) (sq (d-A)) := by
  have t := maxBoth (sq d) (sq (d-A))
  by_cases z : y ≤ d
  · have f := Rat.mul_nonneg a (show 0 ≤ 2*d-y by grind)
    apply Rat.le_trans _ t.1
    unfold sq
    grind
  · have f := Rat.mul_nonneg (show 0 ≤ A-y by grind) (show 0 ≤ A+y-2*d by grind)
    apply Rat.le_trans _ t.2
    unfold sq
    grind

theorem volumeScale {ρ b d D a e K R Z m y t : Rat}
    (unit : R*ρ=1) (nn : 0 ≤ ρ) (re : ρ ≤ e)
    (small : 1 ≤ K) (pa : 0 ≤ a)
    (pm : 0 ≤ m) (limit : m ≤ Z) (vd : 0 ≤ D*ρ) (vd' : D*ρ ≤ a*m)
    (cost : t ≤ y) (pay : y ≤ b + (d-D)*(d-D)+R*((K+m)*(K+m)-K)) :
    t*ρ*ρ-b*ρ*ρ ≤ max (sq (d*ρ)) (sq (d*ρ-a*Z)) + e*(sq (K+Z)-K) := by
  have h := Rat.mul_le_mul_of_nonneg_left limit pa
  have x := squareEnds (d:=d*ρ) vd (Rat.le_trans vd' h)
  have n := Rat.mul_nonneg (show 0 ≤ K+m by grind) (show 0 ≤ K+m-1 by grind)
  have c := Rat.mul_le_mul_of_nonneg_left re
    (show 0 ≤ (K+m)*(K+m)-K by grind)
  have d2 := Rat.mul_nonneg (show 0 ≤ Z-m by grind) (show 0 ≤ 2*K+Z+m by grind)
  have c2 := Rat.mul_le_mul_of_nonneg_left
    (show (K+m)*(K+m) ≤ (K+Z)*(K+Z) by grind) (Rat.le_trans nn re)
  have p := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans cost pay) (qSquare ρ)
  have g : R*((K+m)*(K+m)-K)*(ρ*ρ) = ((K+m)*(K+m)-K)*ρ := by
    calc
      _ = R*ρ * (((K+m)*(K+m)-K)*ρ) := by grind
      _ = _ := by rw [unit,Rat.one_mul]
  have u : t*ρ*ρ-b*ρ*ρ ≤ sq (d*ρ-D*ρ)+((K+m)*(K+m)-K)*ρ := by
    unfold sq
    grind
  have v : ((K+m)*(K+m)-K)*ρ ≤ e*(sq (K+Z)-K) := by
    unfold sq
    grind
  grind

theorem deficitScale {w : V → Rat} {a ρ : Rat}
    (frame : Frame G P r) (subL : ∀ i, L i → P i)
    (nn : 0 ≤ ρ) (pw : ∀ i, L i → 0 ≤ w i)
    (narrow : ∀ i, L i → (bDef G P r i:Rat)*ρ ≤ a) :
    0 ≤ deficit G P L r w * ρ ∧
    deficit G P L r w * ρ ≤ a * rows L w := by
  unfold deficit
  constructor
  · apply Rat.mul_nonneg _ nn
    apply qNonneg
    intro i li
    exact Rat.mul_nonneg (pw i li)
      (Rat.intCast_nonneg.mpr (Int.sub_nonneg.mpr (frame.limit i (subL i li))))
  · rw [←qRight,←qMul]
    apply qMono
    intro i li
    rw [Rat.mul_assoc,Rat.mul_comm a]
    exact Rat.mul_le_mul_of_nonneg_left (narrow i li) (pw i li)

theorem unionEstimate {w : V → Rat} {a ρ e M Z : Rat}
    (frame : Frame G P r) (tangent : Tangents G r)
    (heavy : HasHeavy G P L W) (subL : ∀ i, L i → P i)
    (hk : 2 ≤ k) (enough : k+size L ≤ r)
    (unit : (r:Rat)*ρ=1) (nn : 0 ≤ ρ) (re : ρ ≤ e) (pa : 0 ≤ a)
    (narrow : ∀ i, L i → (bDef G P r i:Rat)*ρ ≤ a)
    (large : 1 ≤ M)
    (pw : ∀ i, L i → 0 ≤ w i) (cap : ∀ i, L i → M*w i ≤ 1)
    (sumw : M*rows L w ≤ Z) :
    let d := ((size W-k*r:Int):Rat)*ρ
    M*(totalPrice G P L W w*ρ*ρ) - (beta G W r k:Rat)*ρ*ρ ≤
      max (sq d) (sq (d-a*Z)) + e*(sq ((k:Rat)+Z)-(k:Rat)) := by
  let p := fun i => M*w i
  have low (i : V) (li : L i) : 0 ≤ p i :=
    Rat.mul_nonneg (by grind) (pw i li)
  have b := mixed frame tangent heavy subL hk enough p (fun i h => ⟨low i h,cap i h⟩)
  have c := priceLift G P L W pw large
  have t := deficitScale frame subL nn low narrow
  have small : (1:Rat) ≤ (k:Rat) :=
    Rat.intCast_le_intCast.mpr (show (1:Int) ≤ k by omega)
  have total : rows L p ≤ Z := by unfold p; rw [qMul]; exact sumw
  have z := volumeScale unit nn re small pa (qNonneg low) total t.1 t.2 c b
  intro d
  rw [show M*(totalPrice G P L W w*ρ*ρ) = M*totalPrice G P L W w*ρ*ρ by grind]
  exact z

end FixGraph.Front.Replacement
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.unionEstimate
