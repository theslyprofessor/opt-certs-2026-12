/- Derived from LightCredit.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760Issue
import LowTry1760Primary

/-! Light rows use a private clique C and an enlarged primary B. -/
noncomputable section
open Classical FixGraph.Front.Inversion FixGraph.Front.Replacement
namespace FixGraph.Front.Extension
set_option maxHeartbeats 3700000

variable {V : Type} [Space V] {G : Graph V} {P C A B : V → Prop}
variable {r : Int} {ρ e a u l q δ Δ : Rat}

theorem fullIssue (frame : Frame G P r) (pρ : 0 ≤ ρ) (unit : (r:Rat)*ρ=1)
    (ep : ρ ≤ e) (pq : 0 < q) (uq : q ≤ 1)
    (threshold : q/2+δ+e ≤ l)
    (guard : a < q*(l+a-e-q/2))
    (row : clique G C) (sub : ∀ v, C v → B v)
    (mass : (size C:Rat)*ρ=1-u) (nn : 0 ≤ u) (small : u ≤ a)
    (extra : (size B:Rat)*ρ ≤ 1+δ) :
    ∃ f : V → Rat, Earned G B C ρ l (l-q/2-δ-e) q (l+a-e-q/2) f := by
  have h := Rat.mul_nonneg (show 0 ≤ 1-q by grind) (show 0 ≤ a-u by grind)
  have high : u < q*(l+u-e-q/2) := by grind
  have pos : 0 < l+u-e-q/2 := by
    apply (Rat.mul_lt_mul_right pq).mp
    grind
  have z : debt G C=0 := by rw [debt,cliqueVol row,Int.sub_self]
  have t := Rat.mul_nonneg pρ nn
  refine issue frame pρ unit (D:=C) (d:=l+u-e-q/2) (fun _ h => h) sub
    pos (by grind) (Rat.le_of_lt pq) (by grind) ?_ (by grind) (by grind)
  rw [slack2,z,mass,Rat.intCast_ofNat]
  grind

theorem discountIssue (frame : Frame G P r) (pρ : 0 ≤ ρ) (unit : (r:Rat)*ρ=1)
    (ep : ρ ≤ e) (pq : 0 ≤ q) (threshold : q/2+δ+e < l)
    (sub : ∀ v, C v → B v) (mass : (size B:Rat)*ρ=1+Δ)
    (nn : 0 ≤ Δ) (upper : Δ ≤ δ)
    (guard : slack2 G B ρ + 2*q*Δ ≤ 2*q*(l-e-q/2)) :
    ∃ f : V → Rat, Earned G B C ρ l (l-q/2-δ-e) q (l-e-q/2) f := by
  exact issue frame pρ unit (D:=B) (d:=l-Δ-e-q/2) sub (fun _ p => p)
    (by grind) (by grind) pq (by grind) (by grind) (by grind) (by grind)

/-- w is an upper bound on the normalized missing mass of each
    assigned point in the original private clique. -/
theorem enlargedCost {w : Rat}
    (pρ : 0 ≤ ρ) (row : clique G C)
    (cut : ∀ v, I (B v)=I (C v)+I (A v))
    (cap : ∀ v, A v → missed G C ρ v ≤ w) :
    (debt G B:Rat)*ρ*ρ ≤ 2*((size A:Rat)*ρ)*w+((size A:Rat)*ρ)*((size A:Rat)*ρ) := by
  have z : debt G C = 0 := by rw [debt,cliqueVol row,Int.sub_self]
  have h := qMono cap
  unfold missed at h
  rw [qRight,qCast,qConst] at h
  have t := Rat.mul_le_mul_of_nonneg_right h pρ
  have m := Rat.intCast_le_intCast.mpr (debtHigh G A)
  rw [Rat.intCast_mul] at m
  have d := Rat.mul_le_mul_of_nonneg_right m (Rat.mul_nonneg pρ pρ)
  rw [debtCut cut,z,Rat.intCast_add,Rat.intCast_add,Rat.intCast_mul,
    Rat.intCast_ofNat,Rat.intCast_ofNat]
  grind

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.fullIssue
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.discountIssue
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.enlargedCost
