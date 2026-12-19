/- Derived from SevenQuote.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760SevenCaps
noncomputable section
open Classical Private617
namespace FixGraph.Front.Inversion
open FixGraph.Front.Replacement
set_option maxHeartbeats 6400000
set_option maxRecDepth 62000

def OneQuote (U e eta high K Q land a C W H E EL D1 d y extra : Rat)
    (present : Bool) : Prop :=
  (if present then (C-W)/E+W/min y E else C/E)+extra < d ∨
  ∃ t : Rat, 0 < t ∧ t ≤ 1 ∧
    let w := t*E
    let j := if present then min 1 (w/y) else (0:Rat)
    let fixup := if present then W*max 0 (1/y-1/w) else (0:Rat)
    let bound := fun (u v : Rat) =>
      0 < v ∧ soloTier U e eta high K Q land a t u v j/w+fixup+extra < d
    let q := E/H
    t*EL ≥ d ∧ (bound t (t*(2-t)) ∨
      (E ≤ H ∧ w*(H-D1) ≥ d*H) ∧ bound (t*q) (1-sq (1-t*q)-sq (1-q)))

variable {s : Seven} {U e eta high K Q land a C W : Rat} {present : Bool}
variable {E H EL D1 d y extra : Rat}

theorem SevenCaps.chosen
    (h : SevenCaps s U e eta high K Q land a C W present)
    (pd : 0 < d) (py : 0 < y) (pl : d ≤ EL) (pe : 0 < E)
    (eh : E ≤ H) (ed : EL ≤ H-D1)
    (test : OneQuote U e eta high K Q land a C W H E EL D1 d y extra present) :
    s.cost E H EL (H-D1) d y+extra < d := by
  have ph : 0 < H := by grind
  have l : 0 < EL := by grind
  have k : 0 < H-D1 := by grind
  rcases test with plain|⟨t,pt,ht,hgd,splitter⟩
  · have p : SevenRates E H EL (H-D1) d 1 1 E :=
      ⟨pe,ph,l,k,pd,by grind,by grind,pe,by grind,by grind,by grind,by grind⟩
    have a := h.direct p py
    grind
  have pw := Rat.mul_pos pt pe
  rcases splitter with ⟨v,ok⟩|⟨⟨_,f⟩,v,ok⟩
  · have tu := Rat.mul_le_mul_of_nonneg_left eh (Rat.le_of_lt pt)
    have td := Rat.mul_le_mul_of_nonneg_left ed (Rat.le_of_lt pt)
    have p : SevenRates E H EL (H-D1) d t t (t*E) :=
      ⟨pe,ph,l,k,pd,by grind,by grind,pw,Rat.le_refl,tu,hgd,by grind⟩
    have a := h.weighted p py (q:=1) (by grind) v (by unfold sq; grind)
    dsimp only at a ok
    grind
  have qpos : 0 < E/H := by rw [Rat.div_def]; exact Rat.mul_pos pe (Rat.inv_pos.mpr ph)
  have qh : (E/H)*H=E := Rat.div_mul_cancel (by grind)
  have qle : E/H ≤ 1 := canR ph (by grind)
  have u := Rat.mul_pos pt qpos
  have ut := Rat.mul_le_mul_of_nonneg_left qle (Rat.le_of_lt pt)
  have wu : t*(E/H)*H=t*E := by rw [Rat.mul_assoc,qh]
  have lo : d ≤ t*(E/H)*(H-D1) := by
    apply canR ph
    rw [show t*(E/H)*(H-D1)*H=t*(E/H)*H*(H-D1) by grind,wu]
    exact f
  have p : SevenRates E H EL (H-D1) d t (t*(E/H)) (t*E) :=
    ⟨pe,ph,l,k,pd,by grind,by grind,pw,Rat.le_refl,by grind,hgd,lo⟩
  have a := h.weighted p py (q:=E/H) rfl v (by grind)
  dsimp only at a ok
  grind

theorem SevenCaps.base {D F HD : Rat}
    (h : SevenCaps s U e eta high K Q land a C W present)
    (pd : 0 < d) (py : 0 < y) (pl : d ≤ EL) (pp : d ≤ HD)
    (pf : 0 < F) (fe : F ≤ E) (fh : F ≤ H) (bd : D ≤ d)
    (test : (if present then (C-W)/F+W/min y F else C/F)+extra < D) :
    s.cost E H EL HD d y+extra < d := by
  have p : SevenRates E H EL HD d 1 1 F :=
    ⟨by grind,by grind,by grind,by grind,pd,by grind,by grind,pf,
      by grind,by grind,by grind,by grind⟩
  have a := h.direct p py
  grind

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.SevenCaps.chosen
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.SevenCaps.base
