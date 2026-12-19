/- Derived from SecantGap.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760Excess
noncomputable section
open Classical
namespace FixGraph.Front
set_option maxHeartbeats 3200000
variable {V : Type} [Space V]
variable {G : Graph V} {P A B W : V → Prop} {r : Int} {i : V}

open Private617
variable {C : Type} [Space C] {k : Int}

/-- Common right side of the two endpoint tests, without the factor L−1. -/
def floorQ (k e d : Rat) := (k+2-e*3*k)*d - sq d - e*k*(k-1)

private theorem lowerScale {r k d v m ρ : Rat}
    (unitR : r*ρ=1) (s : (r*(k+2)-3*k)*d-d*d-r*k*(k-1) ≤ v+k*m) :
    floorQ k ρ (d*ρ) ≤ v*ρ*ρ+k*(m*ρ*ρ) := by
  have q : 0 ≤ ρ*ρ := by
    by_cases t : 0 ≤ ρ
    · exact Rat.mul_nonneg t t
    have u : 0 ≤ -ρ := by grind
    have := Rat.mul_nonneg u u;grind
  have u := Rat.mul_le_mul_of_nonneg_right s q
  have f : ((r*(k+2)-3*k)*d-d*d-r*k*(k-1))*(ρ*ρ) =
      floorQ k ρ (d*ρ) := by
    unfold floorQ sq
    grind
  rw [f,show (v+k*m)*(ρ*ρ) = v*ρ*ρ + k*(m*ρ*ρ) by grind] at u
  exact u

private theorem gapAlgebra {k e d v m L J δ : Rat}
    (a : floorQ k e d ≤ v+k*m) (b : v+δ ≤ 2*m)
    (hk : 1 ≤ k) (hL : 2 ≤ L) (c : 2*L*m-v ≤ J) :
    (L-1)*floorQ k e d + (L+k/2)*δ ≤ (1+k/2)*J := by
  have u := Rat.mul_nonneg (show 0 ≤ L-1 by grind) (show 0 ≤ v+k*m-floorQ k e d by grind)
  have w := Rat.mul_nonneg (show 0 ≤ 2*L+k by grind) (show 0 ≤ 2*m-v-δ by grind)
  have y := Rat.mul_nonneg (show 0 ≤ 2+k by grind) (show 0 ≤ J-2*L*m+v by grind)
  grind

private theorem weakFloor {ρ e k d : Rat} (h : ρ≤e) (u : 1≤k) (v : 0≤d) :
    floorQ k e d ≤ floorQ k ρ d := by
  have hk : 0≤k := by grind
  have w := Rat.mul_nonneg (show 0 ≤ e-ρ by grind)
    (Rat.mul_nonneg hk (show 0 ≤ 3*d+k-1 by grind))
  unfold floorQ
  grind

/-- The endpoint obstruction, including the discrete bonus (L+k/2)dρ. -/
theorem gapNecessary (c : V → V → C) (s : ∀ x y, c x y = c y x) (j : C)
    (W : V → Prop) (D : V → V → Prop) (hr : 2≤r) (hk : 1 ≤ k)
    (colors : num C = r) (caps : ∀ i, cap (layer c s i) (allV V) r)
    (subG : ∀ x y, W x → W y → G.adj x y → (layer c s j).adj x y)
    (p : cap (augmented G D) W k)
    {ρ e L d J : Rat} (unitR : (r:Rat)*ρ=1) (u : ρ≤e) (hL : 2≤L)
    (hs : d=((size W-k*r:Int):Rat)*ρ) (hd : 0≤d)
    (charge : 2*L*((cost D W:Rat)*ρ*ρ) - (beta G W r k:Rat)*ρ*ρ ≤ J) :
    (L-1)*floorQ k e d + (L+(k:Rat)/2)*(d*ρ) ≤ (1+(k:Rat)/2)*J := by
  have top := Rat.intCast_le_intCast.mpr (excessTop W D hr hk p).1
  have low := Rat.intCast_le_intCast.mpr (excessBottom c s j W D hk colors caps subG p)
  unfold floorAt at low
  simp only [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_ofNat,Rat.intCast_sub] at top low hs
  have floor := lowerScale unitR low
  have q : 0≤ρ*ρ := by
    by_cases l : 0≤ρ
    · exact Rat.mul_nonneg l l
    have t : 0≤ -ρ := by grind
    have := Rat.mul_nonneg t t;grind
  have hk' : (1:Rat) ≤ k := by
    simpa only [Rat.intCast_ofNat] using Rat.intCast_le_intCast.mpr hk
  rw [← hs] at floor
  have zz := Rat.le_trans (weakFloor u hk' hd) floor
  have t := Rat.mul_le_mul_of_nonneg_right top q
  have f : (beta G W r k:Rat)*ρ*ρ + d*ρ ≤ 2*((cost D W:Rat)*ρ*ρ) := by
    rw [hs];grind
  exact gapAlgebra zz f hk' hL charge

end FixGraph.Front
set_option pp.fullNames true in
#print axioms FixGraph.Front.gapNecessary
