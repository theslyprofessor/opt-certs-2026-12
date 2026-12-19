/- Derived from LongTerms.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760LongCaps
import LowTry1760BlockedTau

noncomputable section
open Classical Private617
namespace FixGraph.Front.Extension
open Replacement Inversion
set_option maxHeartbeats 4500000
set_option maxRecDepth 64000


def mark (v : Row) (e j p : Rat) :=
  (j*lower v e+p)/(1-j*lower v e-p)+1-1/(1-v.w-v.p0)

structure Marked (v : Row) (e j p : Rat) : Prop where
  pos : 0 < j
  room : j*v.l < v.V
  guard : 0 < j*v.l
  activ : 0 ≤ (load v e j p).perA

variable {v : Row} {e j p B prevL : Rat} {prev : Nat}

theorem markedRow (ok : rowOK v 1760 prev B = true)
    (jp : j=1 ∧ p=v.p1 ∨ j=2 ∧ p=v.p2) :
    Marked v (1/1760) j p := by
  let e : Rat := 1/1760
  simp only [rowOK,Bool.and_eq_true,decide_eq_true_eq,sparse,Rat.natCast_ofNat] at ok
  obtain ⟨_,u,_,_,lo,hi,_,_,_,_,_,_,_,_,pa,_,_,pw,_,top,_,_,_,_,_,_,_,_,p1,p2,p3,q,_⟩ :=
    ok.1.1.1.1
  clear ok
  have nj : 0 < j := by grind
  have caseJ : j=1 ∨ j=2 := by grind
  change v.w < lower v e at lo
  change lower v e ≤ v.l at hi
  have pl : 0 < lower v e := by grind
  have pv : 2*lower v e < v.V := by grind
  have u0 : j*lower v e < v.V := by rcases caseJ with rfl|rfl <;> grind
  have a := nonnegQuot (show 0 ≤ v.p-p by grind) (show 0 < v.V-j*lower v e by grind)
  have c := nonnegQuot (show 0 ≤ 1+(v.p-p)/(v.V-j*lower v e) by grind)
    (show 0 < 1-j*lower v e-p by grind)
  have t := blockedTauPos caseJ pl pv pa u
  have h := nonnegQuot c (Rat.mul_pos t (show 0 < 1-v.V-v.p by grind))
  refine ⟨nj,?_,Rat.mul_pos nj (by grind),?_⟩
  · rcases caseJ with rfl|rfl <;> grind
  · have n : j ≠ 0 := by grind
    dsimp only [load]
    rw [if_neg n]
    exact Rat.le_trans h (maxBoth _ _).1

/-- The large caps used by the interpolation are literal parts of the
decision row, including its improved branch. -/
theorem Marked.terms (g : Marked v e j p) :
    let R := mark v e j p
    let w := j*v.l
    let b := 1-(v.m+e)/2
    let X := 1-v.V-v.p
    let T := v.a/v.m
    let K := load v e j p
    v.m/(b-w) ≤ K.cap ∧ tallCap b v.V X T v.m v.a w R ≤ K.cap ∧
    1/(b-w) ≤ K.c ∧ tallUnit b v.V X T w R ≤ K.c ∧
    1/(b-w) = K.base ∧ (tailPrice b w R v.V-K.base)/(b-v.V) ≤ K.perA := by
  dsimp only [load]
  simp only [if_pos g.guard]
  exact ⟨Rat.le_trans (maxBoth _ _).2 (maxBoth _ _).2,
    Rat.le_trans (maxBoth _ _).1 (maxBoth _ _).2,
    Rat.le_trans (maxBoth _ _).1 (maxBoth _ _).2,
    Rat.le_trans (maxBoth _ _).2 (maxBoth _ _).2,trivial,(maxBoth _ _).2⟩

theorem discountedTerms (v : Row) (e j p l : Rat) :
    let R := mark v e j p
    let w := j*l
    let b := 1-(v.m+e)/2
    let X := 1-v.V-v.p
    let T := v.a/v.m
    let C := capAt v e j p l
    v.m/(b-w) ≤ C ∧ tallCap b v.V X T v.m v.a w R ≤ C := by
  let b := 1-(v.m+e)/2
  let T := v.a/v.m
  dsimp only [capAt,tallCap]
  by_cases cut : v.V < b-T
  · have n : ¬ b-T ≤ v.V := by grind
    unfold b T at n cut
    simp only [if_neg n,if_pos cut]
    exact ⟨Rat.le_trans (maxBoth _ _).1 (maxBoth _ _).2,
           Rat.le_trans (maxBoth _ _).2 (maxBoth _ _).2⟩
  · have n : b-T ≤ v.V := by grind
    unfold b T at n cut
    simp only [if_pos n,if_neg cut]
    exact ⟨Rat.le_trans (maxBoth _ _).1 (maxBoth _ _).2,
           Rat.le_trans (maxBoth _ _).2 (maxBoth _ _).2⟩

theorem Marked.positive (g : Marked v e j p) (guard : ZeroGuards v e) :
    let K := load v e j p
    0 ≤ K.cap ∧ 0 ≤ K.base ∧ 0 ≤ K.perA ∧ 0 ≤ K.c := by
  obtain ⟨a,_,b,_,c,_⟩ := g.terms
  have u := g.room
  have y := guard.below
  have w : 0 < 1-(v.m+e)/2-j*v.l := by grind
  have t := nonnegQuot (show (0:Rat) ≤ 1 by decide +kernel) w
  exact ⟨Rat.le_trans (nonnegQuot (Rat.le_of_lt guard.mass) w) a,by rw [←c]; exact t,
    g.activ,Rat.le_trans t b⟩

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.markedRow
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Marked.terms
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.discountedTerms
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Marked.positive
