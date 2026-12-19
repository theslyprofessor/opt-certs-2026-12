/- Derived from HighPay.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Adapted imports and estimates for the three-row argument in the 1,760 proof. -/
import HighRate
import LowNewHighScale
import LowNewRoute

noncomputable section
open Classical
namespace FixGraph.Front.Route
open FixGraph.Front.Replacement
set_option maxHeartbeats 4200000
set_option maxRecDepth 30000
variable {V : Type} [Space V]
variable {G : Graph V} {P Z : V → Prop} {i j : V} {r : Int} {π : V → V}

theorem spareNN (G : Graph V) (Z : V → Prop) (e : Rat) (pe : 0 ≤ e) :
    0 ≤ spare G Z e := by
  have a : 0 ≤ vol G Z := nonneg fun _ => Int.mul_nonneg (nn _) (dn _ _ _)
  have w := Rat.mul_nonneg (Rat.mul_nonneg pe pe) (Rat.intCast_nonneg.mpr a)
  unfold spare
  grind

theorem lossPair (F : Frame G P r) (m : cap G (allV V) r) (a : P i) (b : P j)
    (ij : i ≠ j) (w : cheapest G P π) {x : V} (owner : π x=i) (nj : G.adj x j)
    (e : Rat) (pe : 0 ≤ e) :
    let A := sole G P i
    let B := sole G P j
    loss G A e x ≤ loss G B e x ∧
    loss G A e x * loss G B e x ≤ crossMass G A B e := by
  have ni := (w x).2.1
  have small := (w x).2.2 j b nj
  rw [owner] at ni small
  refine ⟨Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr small) pe,?_⟩
  have le := rectangle (A:=sole G P i) (B:=sole G P j)
    (fun _ p => p.1) (fun _ p => p.1)
    (joinMisses F m a b ij (twoNeighbours F a b ij ni nj))
  have q := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr le) (Rat.mul_nonneg pe pe)
  rw [Rat.intCast_mul] at q
  unfold crossMass loss
  grind

/-- A high group belongs to the fixed cheapest assignment. Its excess
    price is paid once by its own induced volume plus a deficit product. -/
theorem highPrice (F : Frame G P r) (m : cap G (allV V) r) (a : P i) (b : P j)
    (ij : i ≠ j) (w : cheapest G P π)
    {e ε u Q W K : Rat} (pe : 0 ≤ e) (unit : e*((r-1:Int):Rat)=1)
    (sl : e+e*e ≤ ε) (R : Rate u ε Q W K)
    (d : ∀ x, Z x → π x=i ∧ G.adj x j ∧ u < loss G (sole G P i) e x)
    (cap : prod (sole G P i) (sole G P j) e r ≤ Q) :
    rows Z (fun x => e*(loss G (sole G P i) e x-u)) ≤
      prod (sole G P i) (sole G P j) e r*K+spare G Z e := by
  have t (x : V) (z : Z x) : G.adj x i ∧ G.adj x j := by
    rw [←(d x z).1]
    exact ⟨(w x).2.1,(d x z).2.1⟩
  obtain ⟨upper,bal⟩ := groupBalance F m a b ij t e ε pe unit sl
  have d0 (y : V) (p : P y) :=
    Rat.mul_nonneg pe (Rat.intCast_nonneg.mpr (Int.sub_nonneg_of_le (F.limit y p)))
  have p := Rat.mul_nonneg (Rat.mul_nonneg (d0 i a) (d0 j b)) R.kn
  have h : prod (sole G P i) (sole G P j) e r+ε ≤ u*(1-u) := by
    have t1 := R.top
    grind
  refine slopeBill R.un pe (spareNN G Z e pe) p upper h bal ?_
  intro x z
  obtain ⟨own,nj,hot⟩ := d x z
  obtain ⟨low,cross⟩ := lossPair F m a b ij w own nj e pe
  obtain ⟨small,rate⟩ := R.applies cap hot low cross upper
  exact ⟨hot,low,small,cross,rate⟩

end FixGraph.Front.Route
set_option pp.fullNames true in
#print axioms FixGraph.Front.Route.highPrice
