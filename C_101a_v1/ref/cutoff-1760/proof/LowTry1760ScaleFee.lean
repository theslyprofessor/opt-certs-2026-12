/- Derived from ScaleFee.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760CapBasics
import LowTry1760MixPrice
noncomputable section
open Classical Private617
namespace FixGraph.Front.Replacement
set_option maxHeartbeats 3600000

theorem boxSquare {z x y : Rat} (a : -x ≤ z) (b : z ≤ y) :
    sq z ≤ max (sq x) (sq y) := by
  have h := maxBoth (sq x) (sq y)
  by_cases p : 0 ≤ z
  · have d := Rat.mul_nonneg (show 0 ≤ y-z by grind) (show 0 ≤ y+z by grind)
    apply Rat.le_trans _ h.2
    unfold sq
    grind
  · have d := Rat.mul_nonneg (show 0 ≤ x+z by grind) (show 0 ≤ x-z by grind)
    apply Rat.le_trans _ h.1
    unfold sq
    grind

theorem countSquare {K t T α : Rat} (small : 1 ≤ K) (lo : 0 ≤ α)
    (pt : 0 ≤ t) (top : t ≤ T) :
    0 ≤ sq (α*K+t)-sq α*K ∧
      sq (α*K+t)-sq α*K ≤ sq (α*K+T)-sq α*K := by
  have x := Rat.mul_nonneg lo (show 0 ≤ K by grind)
  have k := Rat.mul_nonneg (qSquare α)
    (Rat.mul_nonneg (show 0 ≤ K by grind) (show 0 ≤ K-1 by grind))
  have h := Rat.mul_nonneg pt (show 0 ≤ 2*(α*K)+t by grind)
  have u := Rat.mul_nonneg (show 0 ≤ T-t by grind) (show 0 ≤ 2*(α*K)+t+T by grind)
  unfold sq
  constructor <;> grind

def feeNumer (α x eta width count K e : Rat) :=
  max (sq (α*x)) (sq (α*eta+width)) + e*(sq (α*K+count)-sq α*K)

/-- All masses are in raw ordered pairs before multiplication by ρ².
The scale ρ here is the reciprocal of r times the copy count. -/
theorem feeScale {K α D T E G S M f b x eta count width e ρ : Rat}
    (small : 1 ≤ K) (lo : 0 ≤ α) (re : 0 ≤ E*ρ*ρ) (err : E*ρ*ρ ≤ e)
    (ps : -x ≤ S*ρ) (hs : S*ρ ≤ eta) (pd : 0 ≤ D*ρ) (hd : D*ρ ≤ width)
    (pt : 0 ≤ T) (ht : T ≤ count) (pg : 0 ≤ G)
    (avg : M*α*f ≤ α*b+(α*S+D)*(α*S+D)-α*α*G+
       E*((α*K+T)*(α*K+T)-α*α*K)) :
    M*α*(f*ρ*ρ) ≤ α*(b*ρ*ρ) + feeNumer α x eta width count K e := by
  have a := Rat.mul_le_mul_of_nonneg_left ps lo
  have p := Rat.mul_le_mul_of_nonneg_left hs lo
  have box := boxSquare (x:=α*x) (y:=α*eta+width) (z:=(α*S+D)*ρ)
    (by grind) (by grind)
  have d := countSquare small lo pt ht
  have u := Rat.mul_le_mul_of_nonneg_right err d.1
  have v := Rat.mul_le_mul_of_nonneg_left d.2 (Rat.le_trans re err)
  have r := Rat.mul_nonneg (Rat.mul_nonneg (qSquare α) pg) (qSquare ρ)
  have c := Rat.mul_le_mul_of_nonneg_right avg (qSquare ρ)
  unfold feeNumer
  unfold sq at box u v ⊢
  grind

theorem extractFee {M α f b Z w δ : Rat} (pl : 1 < M) (pa : 0 < α)
    (avg : M*α*f ≤ α*b + Z)
    (added : b-f ≤ 2*(w*δ)) :
    b/2 ≤ Z/(2*α*(M-1)) + (M*w/(M-1))*δ := by
  have p : 0 < M-1 := by grind
  have den := Rat.mul_pos (Rat.mul_pos (show (0:Rat)<2 by grind) pa) p
  have e := Rat.mul_le_mul_of_nonneg_left added (Rat.mul_nonneg (show 0 ≤ M by grind)
    (Rat.le_of_lt pa))
  have u : Z/(2*α*(M-1))*(2*α*(M-1))=Z := Rat.div_mul_cancel (by grind)
  have v : M*w/(M-1)*(M-1)=M*w := Rat.div_mul_cancel (by grind)
  have z : b/2*2=b := Rat.div_mul_cancel (by grind)
  apply canR den
  have h : (Z/(2*α*(M-1)) + (M*w/(M-1))*δ) * (2*α*(M-1)) =
      Z+2*α*δ*(M*w) := by
    calc
      _ = Z/(2*α*(M-1))*(2*α*(M-1)) + 2*α*δ*(M*w/(M-1)*(M-1)) := by grind
      _ = _ := by rw [u,v]
  have h' : b/2*(2*α*(M-1)) = b*α*(M-1) := by rw [←Rat.mul_assoc,←Rat.mul_assoc,z]
  rw [h,h']
  grind

end FixGraph.Front.Replacement
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.feeScale
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.extractFee
