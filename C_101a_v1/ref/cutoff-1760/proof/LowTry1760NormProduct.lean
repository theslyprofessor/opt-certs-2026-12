/- Derived from NormProduct.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760LineProduct

noncomputable section
namespace FixGraph.Front.Inversion
open FixGraph.Front.Replacement (qSquare minCaps)
set_option maxHeartbeats 5000000
set_option maxRecDepth 60000

variable {q x y u v d z t E B ρ : Rat} {g e b D n : Rat}

private theorem upperIncrement
    (pos : 0 ≤ q) (low : -g ≤ d) (hi : d ≤ g) (re : 0 ≤ E ∧ E ≤ e)
    (land : 0 ≤ z ∧ z ≤ D) (count : 0 ≤ t ∧ t ≤ n) :
    2*d*z+z*z+E*(2*q*t+t*t) ≤ (2*g*D + D*D + e*n*n) + q*(2*e*n) := by
  have h : 0 ≤ g := by grind
  have za := Rat.mul_le_mul_of_nonneg_right hi land.1
  have zb := Rat.mul_le_mul_of_nonneg_left land.2 h
  have zc := Rat.mul_nonneg (show 0 ≤ D-z by have := land.2; grind)
    (show 0 ≤ D+z by obtain ⟨_,_⟩ := land; grind)
  have ta := Rat.mul_nonneg (show 0 ≤ n-t by have := count.2; grind)
    (show 0 ≤ n+t by obtain ⟨_,_⟩ := count; grind)
  have tb := Rat.mul_le_mul_of_nonneg_left count.2 pos
  have tc : 2*q*t+t*t ≤ 2*q*n+n*n := by grind
  have td := Rat.mul_le_mul_of_nonneg_left tc re.1
  have te := Rat.mul_le_mul_of_nonneg_right re.2
    (show 0 ≤ 2*q*n+n*n by
      have u := Rat.mul_nonneg pos (Rat.le_trans count.1 count.2)
      have := qSquare n
      grind)
  grind

theorem normProduct
    (hq : 2 ≤ q) (dx : (q-1)*x=u*ρ) (dy : (q-1)*y=v*ρ)
    (low : -g ≤ d*ρ) (hi : d*ρ ≤ g)
    (re : 0 ≤ E*ρ*ρ ∧ E*ρ*ρ ≤ e) (fee : B*ρ*ρ ≤ 2*b)
    (land : 0 ≤ z*ρ ∧ z*ρ ≤ D) (count : 0 ≤ t ∧ t ≤ n)
    (raw : q*(2*u*v) ≤ (q-1)*d*d+
      q*(E*q*(q-1)+min B (2*d*z+z*z+E*(2*q*t+t*t)))) :
    crosses q x y g e b D n := by
  have pos : 0 ≤ q := by grind
  have px := Rat.mul_nonneg (show 0 ≤ g-d*ρ by grind) (show 0 ≤ g+d*ρ by grind)
  have dp := Rat.mul_nonneg (show 0 ≤ q-1 by grind) px
  have ep := Rat.mul_le_mul_of_nonneg_left re.2
    (Rat.mul_nonneg (qSquare q) (show 0 ≤ q-1 by grind))
  have scales : ((q-1)*x)*((q-1)*y)=(u*ρ)*(v*ρ) := by rw [dx,dy]
  have sc : 2*q*(q-1)*(q-1)*(x*y)=q*(2*u*v)*(ρ*ρ) := by
    have := congrArg (fun a => 2*q*a) scales
    grind
  have h := Rat.mul_le_mul_of_nonneg_right raw (qSquare ρ)
  have a := minCaps B (2*d*z+z*z+E*(2*q*t+t*t))
  have h1 := Rat.mul_le_mul_of_nonneg_left
    (Rat.mul_le_mul_of_nonneg_right a.1 (qSquare ρ)) pos
  have hb := Rat.mul_le_mul_of_nonneg_left fee pos
  have h2 := Rat.mul_le_mul_of_nonneg_left
    (Rat.mul_le_mul_of_nonneg_right a.2 (qSquare ρ)) pos
  have ht := Rat.mul_le_mul_of_nonneg_left (upperIncrement pos low hi re land count) pos
  unfold crosses payCross
  constructor <;> grind

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.normProduct
