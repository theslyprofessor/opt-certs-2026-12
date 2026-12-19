/- Derived from SlotResidual.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760SlotChord
noncomputable section
open Classical Private617
namespace FixGraph.Front.Extension
open Replacement Inversion
set_option maxHeartbeats 5600000
set_option maxRecDepth 65000

variable {a b c t f F p q s x y z w k d e D U A B C : Rat}
variable {v : Row} {j : Rat}

private theorem upperChord (g : LightGuard v e) (pe : 0 ≤ e) (kt : 0 ≤ k)
    (kh : k ≤ 1) (eq : z=k*w) (lo : lower v e ≤ x)
    (pc : 0 ≤ capAt v e j p x) :
    0 ≤ upperDisc v e j p z x ∧ upperDisc v e j p z x ≤ k*upperDisc v e j p w x := by
  have a := g.pDisc
  let b := x-(v.Q/2+extraL v+e)
  have h := liftPart (show 0 ≤ b by unfold b; grind) kt kh eq pc
  rw [show z-b=z-x+v.Q/2+extraL v+e by unfold b; grind,
    show w-b=w-x+v.Q/2+extraL v+e by unfold b; grind] at h
  exact h

private theorem highPart (g : LightGuard v e) (top : 2*v.l < v.V) :
    lower v e ≤ highDiscount v e := by
  have a := g.high
  let b := v.a*(v.V-2*lower v e)
  have p : 0 ≤ b := Rat.mul_nonneg (Rat.le_of_lt g.pa) (by grind)
  have eq : b/v.Q*v.Q=b := Rat.div_mul_cancel (by have := g.pQ; grind)
  have nn : 0 ≤ b/v.Q := Rat.le_of_mul_le_mul_right (by grind) g.pQ
  apply leMinCaps a
  unfold b at nn
  grind

private theorem upperMaxChord (g : LightGuard v e) (pe : 0 ≤ e) (top : 2*v.l < v.V)
    (kt : 0 ≤ k) (kh : k ≤ 1) (eq : z=k*w)
    (pl : 0 ≤ capAt v e j p (lower v e)) (ph : 0 ≤ capAt v e j p (highDiscount v e)) :
    let h := fun a => max (upperDisc v e j p a (lower v e)) (upperDisc v e j p a (highDiscount v e))
    0 ≤ h z ∧ h z ≤ k * h w := by
  intro h
  obtain ⟨nn,left⟩ := upperChord g pe kt kh eq Rat.le_refl pl
  have right := (upperChord g pe kt kh eq (highPart g top) ph).2
  exact ⟨Rat.le_trans nn (maxBoth _ _).1,
    maxUnder (Rat.le_trans left (Rat.mul_le_mul_of_nonneg_left (maxBoth _ _).1 kt))
      (Rat.le_trans right (Rat.mul_le_mul_of_nonneg_left (maxBoth _ _).2 kt))⟩

/-- The unary allowance is bounded on every segment from zero by the
endpoint value times the fraction of the total unused credit. -/
theorem residualChord (g : LightGuard v e) (pe : 0 ≤ e) (top : 2*v.l < v.V)
    (ok : capOk v e j p = true) (pw : 0 ≤ w)
    (kt : 0 ≤ k) (kh : k ≤ 1) (eq : z=k*w) :
    remnant v e j p z ≤ k*remnant v e j p w := by
  simp only [capOk,decide_eq_true_eq] at ok
  obtain ⟨pl,ph,pc⟩ := ok
  have pl' := Rat.le_of_lt pl
  have ph' := Rat.le_trans pl' ph
  have pc' := Rat.le_trans ph' pc
  have pd : 0 < extraL v := Rat.mul_pos g.pa (by have := g.above; grind)
  have pz : 0 ≤ z := eq.symm ▸ Rat.mul_nonneg kt pw
  have up : z ≤ w := by
    have := Rat.mul_le_mul_of_nonneg_right kh pw
    grind
  have pn := lightPriceNN v e j p w

  have step : lightPrice v e j p z ≤ k*lightPrice v e j p w := by
    apply maxUnder (Rat.mul_nonneg kt pn)
    apply maxUnder
    · let b := v.l-(v.q/2+extraL v+e)
      have a := g.pFull
      have h := liftPart (show 0 ≤ b by unfold b; grind) kt kh eq pc'
      rw [show z-b=z-v.l+(v.q/2+extraL v+e) by unfold b; grind,
        show w-b=w-v.l+(v.q/2+extraL v+e) by unfold b; grind] at h
      have bill : upperFull v e j p w*(1-v.q/(2*(w+v.a+extraL v))) ≤
          lightPrice v e j p w := Rat.le_trans (maxBoth _ _).1 (maxBoth _ _).2
      rw [Rat.add_assoc w] at bill
      rw [Rat.add_assoc z]
      exact chordPrice (by have := g.pa; grind) (Rat.le_of_lt g.pq) pz up kt
        h.1 h.2 pn bill
    · let h := fun r => max (upperDisc v e j p r (lower v e)) (upperDisc v e j p r (highDiscount v e))
      have bill : (if lower v e < v.l then h w*(1-v.Q/(2*(w+extraL v))) else 0) ≤
          lightPrice v e j p w := Rat.le_trans (maxBoth _ _).2 (maxBoth _ _).2
      by_cases sm : lower v e < v.l
      · rw [if_pos sm] at bill ⊢
        obtain ⟨nn,step⟩ := upperMaxChord g pe top kt kh eq pl' ph'
        exact chordPrice pd (Rat.le_of_lt g.pQ) pz up kt nn step pn bill
      rw [if_neg sm]
      exact Rat.mul_nonneg kt pn
  rw [remnantEq,remnantEq,Rat.div_def,Rat.div_def]
  rw [eq] at step ⊢
  grind

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.residualChord
