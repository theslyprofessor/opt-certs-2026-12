/- Derived from RawExpense.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760BandLine
import LowTry1760MixPrice
noncomputable section
open Classical Private617
namespace FixGraph.Front.Inversion
open FixGraph.Front.Replacement (canR qSquare)
set_option maxHeartbeats 5900000
set_option maxRecDepth 60000

variable {q k m g t J ρ A G N W Y : Rat}

def chargeFloor (q k m g t J : Rat) :=
  let h := q-1
  let a := max 0 (m*(q+k)-2*h*g)
  a*a+q*(4*h*m*((q+k-2)-h*t)-(q+3*k)*m*m) ≤ 4*q*h*h*m*J

private theorem scaleMax (p : 0 < ρ) (x : Rat) :
    (max 0 x)*ρ = max 0 (x*ρ) := by
  change (if 0≤x then x else 0)*ρ = if 0≤x*ρ then x*ρ else 0
  by_cases a : 0 ≤ x
  · rw [if_pos a,if_pos (Rat.mul_nonneg a (Rat.le_of_lt p))]
  · have h := Rat.mul_lt_mul_right (c:=ρ) p |>.mpr (show x<0 by grind)
    rw [if_neg a,if_neg (by grind)]
    grind

theorem scaleCharge (p : 0 < ρ) (hN : N*ρ=1) (hA : A*ρ=m) (hG : G*ρ=g)
    (hW : W*ρ=(q-1)*t) (hJ : Y*ρ=J*(A*(q-1)))
    (bill : let s := max 0 (A*(q+k)-2*(q-1)*G)
            s*s+q*(4*(q-1)*A*((q+k-2)*N-W)-(q+3*k)*A*A) ≤ q*4*(q-1)*Y) :
    chargeFloor q k m g t J := by
  let h := q-1
  let s := max 0 (A*(q+k)-2*h*G)
  have r : s*ρ = max 0 (m*(q+k)-2*h*g) := by
    unfold s
    rw [scaleMax p,←hA,←hG]
    congr 1
    grind
  have l : ((q+k-2)*N-W)*ρ = q+k-2-h*t := by
    have := congrArg (fun u => (q+k-2)*u) hN
    unfold h
    grind
  have a : Y*ρ*ρ=J*(m*h) := by
    rw [hJ,←hA]
    unfold h
    grind
  change s*s+q*(4*h*A*((q+k-2)*N-W)-(q+3*k)*A*A) ≤ q*4*h*Y at bill
  have u := Rat.mul_le_mul_of_nonneg_right bill (qSquare ρ)
  change sq (max 0 (m*(q+k)-2*h*g))+q*(4*h*m*((q+k-2)-h*t)-(q+3*k)*m*m) ≤
    4*q*h*h*m*J
  rw [←r,←l]
  unfold sq
  have v := congrArg (fun y => q*4*h*y) a
  have b := congrArg (fun y => q*(4*h*y*(((q+k-2)*N-W)*ρ) - (q+3*k)*y*y)) hA
  grind

variable {a x L M u : Rat}

/-- Clear the normalization of the line estimate in one step. -/
theorem lineToBill (p : 0 < ρ) (pm : 0 < A) (hq : 2 ≤ q)
    (hA : A*ρ=m) (hu : u*ρ=(q-1)*x) (ha : a*(2*(q-1))=m)
    (hJ : Y*ρ=J*(A*(q-1))) (line : x+a-L*J ≤ M) :
    A*(2*u+A) ≤ 2*(M/ρ)*A*(q-1)+2*L*Y := by
  have s := Rat.mul_le_mul_of_nonneg_left line
    (Rat.mul_nonneg (Rat.le_of_lt pm) (show 0 ≤ q-1 by grind))
  have r : M/ρ*ρ=M := Rat.div_mul_cancel (by grind)
  have a1 := congrArg (fun v => A*v) hu
  have a2 := congrArg (fun v => A*v) (ha.trans hA.symm)
  have a3 := congrArg (fun v => L*v) hJ
  have a4 := congrArg (fun v => A*(q-1)*v) r
  apply canR p
  grind

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.scaleCharge
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.lineToBill
