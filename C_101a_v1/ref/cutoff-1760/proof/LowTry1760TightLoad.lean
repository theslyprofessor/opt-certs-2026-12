/- Derived from TightLoad.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760AffineAllowance
import RatRows
noncomputable section
open Classical Private617
namespace FixGraph.Front.Replacement
open FixGraph.Front.Inversion
set_option maxHeartbeats 3600000
set_option maxRecDepth 60000

def tight (v : Row) (e a m : Rat) : Rat :=
  let H := load v e 0 v.p0
  min (allowance v e a m) (H.base*(a+m)+max 0 (H.perA-H.base)*a)

theorem tightPrefix {v : Row} {e h m z a : Rat} (g : ZeroGuards v e)
    (p : PrefixData v e h m z a) : h ≤ z*tight v e a m := by
  let H := load v e 0 v.p0
  let D := max 0 (H.perA-H.base)
  have u := prefixRow g p
  have x : h ≤ z*(H.base*m+H.perA*a) := prefixAffine g p
  have n : 0 ≤ z := Rat.le_trans (Rat.le_of_lt g.w) p.wide
  have q : H.perA-H.base ≤ D := (maxBoth _ _).2
  have y := Rat.mul_le_mul_of_nonneg_right q (Rat.mul_nonneg n p.lo)
  change h ≤ z*(if allowance v e a m ≤ H.base*(a+m)+D*a then allowance v e a m
    else H.base*(a+m)+D*a)
  split
  · exact u
  · grind

theorem tightNonneg {v : Row} {e a m : Rat} (g : ZeroGuards v e)
    (pa : 0 ≤ a) (pm : 0 ≤ m) : 0 ≤ tight v e a m := by
  let H := load v e 0 v.p0
  have n : 0 ≤ H.base*(a+m) := Rat.mul_nonneg (baseNonneg g) (by grind)
  have q := Rat.mul_nonneg (maxBoth 0 (H.perA-H.base)).1 pa
  apply leMinCaps (allowanceNonneg g pa pm)
  change 0 ≤ H.base*(a+m) + max 0 (H.perA-H.base)*a
  grind

theorem tightCap (v : Row) (e a m : Rat) :
    tight v e a m ≤ (load v e 0 v.p0).cap :=
  Rat.le_trans (minCaps _ _).1 (minCaps _ _).1

def Qload (H : Load) (X A : Rat) :=
  min (H.c*X) (H.base*X + max 0 (H.perA-H.base)*A)

variable {V : Type} [Space V] {L : V → Prop}
variable {b m : V → Rat}

theorem tightSum {v : Row} {e X A : Rat} (g : ZeroGuards v e)
    (account : rows L (fun i => b i + m i) ≤ X) (small : rows L b ≤ A) :
    rows L (fun i => tight v e (b i) (m i)) ≤ Qload (load v e 0 v.p0) X A := by
  let H := load v e 0 v.p0
  let D := max 0 (H.perA-H.base)
  apply leMinCaps
  · apply Rat.le_trans _ (Rat.mul_le_mul_of_nonneg_left account (positiveTerms g).2)
    rw [←qMul]
    apply qMono
    intro i _
    unfold tight allowance
    exact Rat.le_trans (minCaps _ _).1 (minCaps _ _).2
  · have p := Rat.mul_le_mul_of_nonneg_left account (baseNonneg g)
    have q := Rat.mul_le_mul_of_nonneg_left small (maxBoth 0 (H.perA-H.base)).1
    have r : H.base*rows L (fun i => b i+m i) + D*rows L b ≤ H.base*X+D*A := by
      change H.base*rows L (fun i => b i+m i) ≤ H.base*X at p
      change D*rows L b ≤ D*A at q
      grind
    apply Rat.le_trans _ r
    rw [←qMul,←qMul,←qAdd]
    apply qMono
    intro i _
    exact (minCaps _ _).2

theorem tightMoment {v : Row} {e X A : Rat} (g : ZeroGuards v e)
    (a0 : ∀ i, L i → 0 ≤ b i) (m0 : ∀ i, L i → 0 ≤ m i)
    (cb : ∀ i, L i → b i ≤ v.a)
    (account : rows L (fun i => b i + m i) ≤ X) (small : rows L b ≤ A) :
    let H := load v e 0 v.p0
    rows L (fun i => tight v e (b i) (m i)*b i) ≤ min (v.a*Qload H X A) (H.cap*A) := by
  intro H
  apply leMinCaps
  · apply Rat.le_trans _ (Rat.mul_le_mul_of_nonneg_left (tightSum g account small) (Rat.le_of_lt g.pos))
    rw [←qMul]
    apply qMono
    intro i li
    rw [Rat.mul_comm v.a]
    exact Rat.mul_le_mul_of_nonneg_left (cb i li) (tightNonneg g (a0 i li) (m0 i li))
  · apply Rat.le_trans _ (Rat.mul_le_mul_of_nonneg_left small (positiveTerms g).1)
    rw [←qMul]
    apply qMono
    intro i li
    exact Rat.mul_le_mul_of_nonneg_right (tightCap _ _ _ _) (a0 i li)

end FixGraph.Front.Replacement
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.tightPrefix
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.tightMoment
