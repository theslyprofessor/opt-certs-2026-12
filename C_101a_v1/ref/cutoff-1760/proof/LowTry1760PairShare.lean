/- Derived from PairShare.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760ShortestShare

/-! Joint cost split for the pair case. The ordinary budget and every
    special width use the same w. -/
noncomputable section
open Classical Private617 FixGraph.Front.Inversion FixGraph.Front.Replacement
namespace FixGraph.Front.Extension
set_option maxHeartbeats 5300000
set_option maxRecDepth 64000

variable {V : Type} [Space V] {G : Graph V} {P L W O S : V → Prop}
variable {A H : V → V → Prop} {v : Row} {l : V → Rat} {F : V → V → Rat}
variable {r i prev : Nat} {B u : Rat} {k : V → Int} {x y j : V}

theorem pairRows (f : V → Rat) (ne : y ≠ x) :
    rows (fun a => a=x ∨ a=y) f = f x + f y := by
  rw [weightedCut (plusOne (W:=fun a => a=x) (v:=y) ne),weightedOne,weightedOne]

theorem Pressure.pairShare (a : Pressure G P L W A H r prev i B u v k l F)
    (hr : 1760 ≤ r) (pj : P j)
    (hx : primary G P L A H j x) (hy : primary G P L A H j y) (no : ¬G.adj x y)
    (bad : collected P F x + collected P F y < v.s)
    (sub : ∀ b, O b → P b) (lit : ∀ b, S b → L b)
    (other : ∀ b, S b → b≠j) (dis : ∀ b, O b → S b → False) :
    let X := fun t => t=x ∨ t=y
    ∃ w, 0 ≤ w ∧ w ≤ v.s ∧ rows O (fun b => rows X (F b)) ≤ v.s-w ∧
      ∀ b, S b → 1-v.a-2*v.l-paidPeak v (1/1760) v.s w ≤
        (size (safeList G X (sole G P) b):Rat)*(r:Rat)⁻¹ := by
  intro X
  have ne : y≠x := by rintro rfl; exact no (G.refl _)
  have out (b t : V) (sb : S b) (xt : X t) : ¬lightPart G P A b t := by
    intro h
    have lb := lit b sb
    have m : primary G P L A H b t := by rw [primary,if_pos lb]; exact h
    have q : primary G P L A H j t := xt.elim (fun e => e.symm ▸ hx) (fun e => e.symm ▸ hy)
    exact other b sb (a.parts.unique (a.stop.sub b lb) pj m q)
  have total : rows X (collected P F) ≤ v.s := by
    unfold X
    rw [pairRows _ ne]
    exact Rat.le_of_lt bad
  have two : size X=2 := by
    unfold X
    rw [addPoint (fun t => t=x) y ne,show size (fun t => t=x)=1 from sing x]
    omega
  have h := a.shortestShare hr sub lit dis out total Rat.le_refl
  rw [two,Rat.intCast_ofNat] at h
  exact h

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Pressure.pairShare
