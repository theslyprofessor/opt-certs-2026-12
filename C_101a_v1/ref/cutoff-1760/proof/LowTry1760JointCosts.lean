/- Derived from JointCosts.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760PartVolume
import LowTry1760RestoreParts

noncomputable section
open Classical
namespace FixGraph.Front.Inversion
set_option maxHeartbeats 3200000

variable {V J : Type} [Space V] [Space J] {G H : Graph V}
variable {X W : V → Prop} {P S : J → Prop} {B : J → V → Prop}

private theorem sqNN (a : Int) : 0 ≤ a*a := by
  by_cases p : 0 ≤ a
  · exact Int.mul_nonneg p p
  have b : 0 ≤ -a := by omega
  have := Int.mul_nonneg b b
  grind

theorem IsSplit.cauchy (s : IsSplit W P B) (q : 0 < size P) (r : Int) :
    (size P*r-size W)*(size P*r-size W) ≤ size P * deficitSq P B r := by
  let m := size P
  let t := size P*r-size W
  let h := fun i => r-size (B i)
  have mass : onS P h = t := by unfold h; rw [onSub,onConst,s.total]
  have e (i : J) : 0 ≤ m*m*(h i*h i)-2*m*t*h i + t*t := by
    have a := sqNN (m*h i-t)
    grind
  have b : 0 ≤ onS P (fun i => m*m*(h i*h i)-2*m*t*h i+t*t) :=
    nonneg fun i => Int.mul_nonneg (nn _) (e i)
  rw [onAdd,onSub,onMul,onMul,onConst,mass] at b
  change t*t ≤ m*onS P (fun i => h i*h i)
  apply Classical.byContradiction
  intro bad
  have z := Int.mul_pos q
    (show 0 < t*t - m*onS P (fun i => h i*h i) by omega)
  unfold m at *
  grind

/-- A slack for the affine volume bound can absorb all added edges
on a union. No independence or equal-size hypothesis on B is needed. -/
theorem IsSplit.joint (s : IsSplit W P B) (q : 0 < size P)
    (G : Graph V) (r A : Int)
    (fee : vol G W + size P*r*r - 2*r*size W ≤
        (size P*r-size W)*(size P*r-size W) + A) :
    size P * clashes G P B ≤
      (size P-1)*(size P*r-size W)*(size P*r-size W) + size P*(A + debtIn G P B) := by
  have c := s.cauchy q r
  have b := s.account G r
  have h := Int.mul_le_mul_of_nonneg_left fee (sz P)
  have e := congrArg (fun x => size P*x) b
  grind

/-- Exact transfer of a no-light and a light estimate to a shared
union in the enlarged graph. The extra charge enters once via the
difference in volume. Private sets contribute zero enlarged debt. -/
theorem IsSplit.jointMin (s : IsSplit W P B) (q : 0 < size P)
    (privateParts : ∀ i, P i → clique G (B i))
    (r A C D : Int)
    (base : vol H W + size P*r*r - 2*r*size W ≤
        (size P*r-size W)*(size P*r-size W) + A)
    (added : vol G W - vol H W ≤ C)
    (joint : vol H W + (vol G W - vol H W) + size P*r*r - 2*r*size W ≤
        (size P*r-size W)*(size P*r-size W) + A + D) :
    size P * clashes G P B ≤
      (size P-1)*(size P*r-size W)*(size P*r-size W) + size P*(A + min C D) := by
  have none (i : J) (a : P i) : debt G (B i) = 0 := by
    rw [debt,cliqueVol (privateParts i a),Int.sub_self]
  have zero : debtIn G P B = 0 := by
    rw [debtIn,onEq (g:=fun _ => 0) none,onConst,Int.mul_zero]
  have t := s.joint q G r (A+min C D) (by omega)
  rw [zero,Int.add_zero] at t
  exact t

theorem subsetGaps (subS : ∀ i, S i → P i) (B : J → V → Prop) (r : Int) :
    let t := size S*r - onS S (fun i => size (B i))
    (-surplus P B r) ≤ t ∧ t ≤ shortage P B r := by
  let d := fun i => r-size (B i)
  have e : onS S d = size S*r - onS S (fun i => size (B i)) := by
    unfold d
    rw [onSub,onConst]
  have p : onS S d ≤ shortage P B r := by
    apply mono
    intro i
    change I (S i)*(r-size (B i)) ≤ I (P i)*max (r-size (B i)) 0
    by_cases t : S i
    · rw [pos t,pos (subS i t),Int.one_mul,Int.one_mul]
      omega
    · rw [neg t,Int.zero_mul]
      exact Int.mul_nonneg (nn _) (by omega)
  have n : onS S (fun i => size (B i)-r) ≤ surplus P B r := by
    apply mono
    intro i
    change I (S i)*(size (B i)-r) ≤ I (P i)*max (size (B i)-r) 0
    by_cases t : S i
    · rw [pos t,pos (subS i t),Int.one_mul,Int.one_mul]
      omega
    · rw [neg t,Int.zero_mul]
      exact Int.mul_nonneg (nn _) (by omega)
  rw [onSub,onConst] at n
  rw [e] at p
  dsimp only
  omega

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.IsSplit.jointMin
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.subsetGaps
