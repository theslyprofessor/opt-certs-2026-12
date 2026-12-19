/- Derived from ResidualGuards.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760ResidualAt
import LowTry1760PaymentThreshold

/-! Numerical guards and actual interval for the discounted threshold. -/
noncomputable section
open Classical Private617 FixGraph.Front.Inversion FixGraph.Front.Replacement
namespace FixGraph.Front.Extension
set_option maxHeartbeats 4800000

variable {v : Row} {e l j p : Rat}

def highDiscount (v : Row) (e : Rat) :=
  min v.l (lower v e+v.a*(v.V-2*lower v e)/v.Q)

theorem Chosen.upperDiscount {V : Type} [Space V] {G : Graph V} {P W : V → Prop}
    {i : V} {ρ : Rat}
    (label : Chosen G P W i v ρ e l) (g : LightGuard v e)
    (top : 2*v.l < v.V) (sm : l < v.l) :
    l ≤ highDiscount v e := by
  obtain ⟨y,d,b,_⟩ := label.witness sm
  have by' := label.cap y d b
  have t := g.high
  have mono : max 0 (missed G (sole G P i) ρ y-2*lower v e) ≤ v.V-2*lower v e := by
    change (if 0 ≤ missed G (sole G P i) ρ y-2*lower v e then
        missed G (sole G P i) ρ y-2*lower v e else 0) ≤ _
    split <;> grind
  have u := Rat.mul_le_mul_of_nonneg_left mono (Rat.le_of_lt g.pa)
  have hq := g.pQ
  have q : v.a*(v.V-2*lower v e)/v.Q*v.Q=v.a*(v.V-2*lower v e) :=
    Rat.div_mul_cancel (by grind)
  apply leMinCaps label.high
  unfold ramp at by'
  exact Rat.le_of_mul_le_mul_right (by grind) hq

private theorem ratioPos {x y : Rat} (p : 0 ≤ x) (h : 0 < y) : 0 ≤ x/y := by
  have t : x/y*y=x := Rat.div_mul_cancel (by grind)
  exact Rat.le_of_mul_le_mul_right (by grind) h

private theorem ratioUnit {x y : Rat} (h : 0 < y) (l : x ≤ y) : x/y ≤ 1 := by
  have t : x/y*y=x := Rat.div_mul_cancel (by grind)
  exact Rat.le_of_mul_le_mul_right (by grind) h

theorem capRegular (g : LightGuard v e)
    (pq : 2*v.a < v.Q) (pm : 0 ≤ v.m) (top : 2*v.l < v.V)
    (vb : v.V < 1-(v.m+e)/2) (room : v.V+v.p < 1)
    (pj : 0 ≤ j) (uj : j ≤ 2) (pp : p ≤ v.p) :
    Controlled (lower v e) (highDiscount v e) (capAt v e j p) := by
  have a := g.pa
  have w := g.pw
  have l := g.low
  have m := g.high
  have q := g.pQ
  have hi : highDiscount v e ≤ v.l := (minCaps _ _).1
  have hi' : highDiscount v e ≤ lower v e+v.a*(v.V-2*lower v e)/v.Q := (minCaps _ _).2
  have t := Rat.mul_le_mul_of_nonneg_right hi' (Rat.le_of_lt q)
  have sq : v.a*(v.V-2*lower v e)/v.Q*v.Q=v.a*(v.V-2*lower v e) :=
    Rat.div_mul_cancel (by grind)
  have jh := Rat.mul_le_mul_of_nonneg_left hi pj
  have jt := Rat.mul_le_mul_of_nonneg_right uj (show 0 ≤ v.l by grind)
  have jl := Rat.mul_le_mul_of_nonneg_left m pj
  refine controlCap rfl a pm (Rat.le_of_lt q) pj
    (by grind) (by grind) (by grind) vb ?_ ?_
  · have z := Rat.mul_le_mul_of_nonneg_right uj (Rat.le_of_lt a)
    have eq : j*v.a/v.Q*v.Q=j*v.a := Rat.div_mul_cancel (by grind)
    have up : j*v.a/v.Q < 1 := (Rat.mul_lt_mul_right q).mp (by grind)
    have pos := ratioPos (Rat.mul_nonneg pj (Rat.le_of_lt a)) q
    split
    · have y := ratioUnit (x:=v.V-2*lower v e) (y:=v.V-lower v e) (by grind) (by grind)
      have h := Rat.mul_le_mul_of_nonneg_left y pos
      grind
    grind
  have pos := ratioPos (x:=v.p-p) (y:=v.V-j*lower v e) (by grind) (by grind)
  exact ratioPos (Rat.mul_nonneg (Rat.le_of_lt a) (by grind)) (by grind)

theorem regularOfRow {R prev : Nat} {tail : Rat} (ok : rowOK v R prev tail = true)
    (arg : (j=1 ∧ p=v.p1) ∨ (j=2 ∧ p=v.p2)) :
    2*v.l < v.V ∧ Controlled (lower v (1/(R:Rat))) (highDiscount v (1/(R:Rat)))
      (capAt v (1/(R:Rat)) j p) := by
  have g := lightGuard ok
  simp only [rowOK,Bool.and_eq_true,decide_eq_true_eq,sparse] at ok
  have base := ok.1.1.1.1
  obtain ⟨_,pq,_,_,_,_,_,_,_,_,_,_,_,_,_,pm,_,_,_,top,vb,_,_,_,_,_,_,
    _,_,p12,p2,room,_⟩ := base
  clear ok
  exact ⟨top,capRegular g pq (Rat.le_of_lt pm) top vb (by grind)
    (by grind) (by grind) (by grind)⟩

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Chosen.upperDiscount
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.regularOfRow
