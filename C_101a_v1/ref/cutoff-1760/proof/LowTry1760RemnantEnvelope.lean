/- Derived from RemnantEnvelope.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760RemnantTerm
import LowTry1760ResidualBill

/-! Pull the zero floor inside the maximum of the two discounted
    rates. This identity also covers a negative reciprocal factor. -/
noncomputable section
open Classical Private617 FixGraph.Front.Replacement
namespace FixGraph.Front.Extension
set_option maxHeartbeats 4700000
set_option maxRecDepth 64000

variable {v : Row} {e j p b : Rat}

theorem mergePositive {x y : Rat} (px : 0 ≤ x) (py : 0 ≤ y) (t : Rat) :
    max (max 0 (x*t)) (max 0 (y*t)) = max 0 (max x y*t) := by
  by_cases h : 0 ≤ t
  · have u := Rat.mul_nonneg px h
    have l := Rat.mul_nonneg py h
    by_cases w : x ≤ y
    · have d := Rat.mul_le_mul_of_nonneg_right w h
      rw [show max x y=y by rw [Rat.max_def,if_pos w]]
      simp only [Rat.max_def]
      grind
    have d := Rat.mul_le_mul_of_nonneg_right (show y ≤ x by grind) h
    rw [show max x y=x by rw [Rat.max_def,if_neg w]]
    simp only [Rat.max_def]
    grind
  have s : 0 ≤ -t := by grind
  have u := Rat.mul_nonneg px s
  have l := Rat.mul_nonneg py s
  have r := Rat.mul_nonneg (Rat.le_trans px (maxBoth x y).1) s
  simp only [Rat.max_def]
  grind

theorem fullLines (g : LightGuard v e) (pe : 0 ≤ e) (cp : 0 ≤ (load v e j p).cap) :
    UpLines (fun z => max 0 (upperFull v e j p z*(1-v.q/(2*(z+v.a+extraL v))))) := by
  let a := v.l-(v.q/2+extraL v+e)
  have pa : 0 < a := by unfold a; have := g.pFull; grind
  have pc : 0 ≤ v.a+extraL v := by have := g.pa; have := g.nonneg; grind
  apply (scaledLines pa pc (Rat.le_of_lt g.pq) cp).same
  intro z
  unfold upperFull
  rw [show z-a=z-v.l+(v.q/2+extraL v+e) by unfold a; grind,
    Rat.add_assoc z v.a]

theorem discLines (g : LightGuard v e) (pe : 0 ≤ e)
    (lo : lower v e ≤ b) (cp : 0 ≤ capAt v e j p b) :
    UpLines (fun z => max 0 (upperDisc v e j p z b*(1-v.Q/(2*(z+extraL v)))) ) := by
  let a := b-v.Q/2-extraL v-e
  have pa : 0 < a := by unfold a; have := g.pDisc; grind
  apply (scaledLines pa g.nonneg (Rat.le_of_lt g.pQ) cp).same
  intro z
  unfold upperDisc
  rw [show z-a=z-b+v.Q/2+extraL v+e by unfold a; grind]

theorem discountLines (g : LightGuard v e) (pe : 0 ≤ e) (top : 2*v.l < v.V)
    (ok : capOk v e j p = true) :
    UpLines (fun z => max 0 (if lower v e < v.l then
      max (upperDisc v e j p z (lower v e)) (upperDisc v e j p z (highDiscount v e)) *
        (1-v.Q/(2*(z+extraL v))) else 0)) := by
  by_cases x : lower v e < v.l
  · simp only [if_pos x]
    simp only [capOk,decide_eq_true_eq] at ok
    have pl := Rat.le_of_lt ok.1
    have ph : 0 ≤ capAt v e j p (highDiscount v e) := Rat.le_trans pl ok.2.1
    have up : lower v e ≤ highDiscount v e := by
      have good := g.high
      have h := Rat.mul_nonneg (Rat.le_of_lt g.pa) (show 0 ≤ v.V-2*lower v e by grind)
      have q := g.pQ
      have eq : v.a*(v.V-2*lower v e)/v.Q*v.Q=v.a*(v.V-2*lower v e) :=
        Rat.div_mul_cancel (by grind)
      have nn : 0 ≤ v.a*(v.V-2*lower v e)/v.Q := canR q (by grind)
      exact leMinCaps g.high (by grind)
    apply ((discLines g pe Rat.le_refl pl).join (discLines g pe up ph)).same
    intro z
    exact mergePositive (Rat.mul_nonneg pl (maxBoth _ _).1)
      (Rat.mul_nonneg ph (maxBoth _ _).1) _
  simp only [if_neg x,show max (0:Rat) 0=0 by decide +kernel]
  exact UpLines.zero

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.discountLines
