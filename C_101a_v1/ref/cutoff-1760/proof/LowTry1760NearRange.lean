/- Derived from NearRange.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760ContactCost

/-! First interpolate the shortage of heavy vertices at the small
endpoint. Then move the prescribed point, with its assignment fixed. -/
noncomputable section
open Classical Private617
namespace FixGraph.Front.Extension
open Replacement Inversion
set_option maxHeartbeats 4500000
set_option maxRecDepth 64000


structure Near (σ e U η D B : Rat) : Prop where
  np : 0 ≤ e
  pos : e < 2*σ
  top : 2*σ-e ≤ 1
  nn : 0 ≤ η
  pay : D < σ
  low : 0 ≤ U
  base : B=1-((U+η)/(2*σ-e)+e)
  order : σ ≤ B/2

variable {σ e U η D B h z : Rat} {s : Seven} {c : Curve}

def lowEnd (σ e U h z : Rat) := 1-((U+h)/(2*σ-e)+e)-z
def firstDue (D z h : Rat) := z-D+h

theorem Near.start (g : Near σ e U η D B) :
    0 < σ ∧ 0 < 2*σ-e ∧ 0 < σ-D := by
  have := g.np; have := g.pos; have := g.pay
  grind

theorem Near.window (g : Near σ e U η D B) (lo : 0 ≤ h) (hi : h ≤ η)
    (p : σ ≤ z) (q : z ≤ B/2) :
    let E := lowEnd σ e U h z
    let H := 1-z-e
    let d := firstDue D z h
    0 < z ∧ 0 < d ∧ z ≤ E ∧ E ≤ H ∧
      d ≤ E-z+d ∧ E-z+d ≤ H-D := by
  intro E H d
  obtain ⟨a,b,r⟩ := g.start
  have u := g.low
  have t := g.top
  have ub := g.base
  have e1 : (U+h)/(2*σ-e)*(2*σ-e)=U+h := Rat.div_mul_cancel (by grind)
  have e2 : (U+η)/(2*σ-e)*(2*σ-e)=U+η := Rat.div_mul_cancel (by grind)
  have t1 := Rat.mul_le_mul_of_nonneg_left t lo
  have f : h ≤ (U+h)/(2*σ-e) := canR b (by grind)
  have k : (U+h)/(2*σ-e) ≤ (U+η)/(2*σ-e) := canR b (by grind)
  unfold E H d lowEnd firstDue at *
  grind

def atLow (c : Curve) (s : Seven) (σ e U D z h : Rat) :=
  let E := lowEnd σ e U h z
  let H := 1-z-e
  let d := firstDue D z h
  c.ends s z E H (E-z+d) (H-D) d

theorem Near.byLoss (g : Near σ e U η D B) (lo : 0 ≤ h) (hi : h ≤ η)
    (atB : B/2 ≤ c.corner)
    (left : atLow c s σ e U D σ 0) (right : atLow c s σ e U D σ η) :
    atLow c s σ e U D σ h := by
  have u := g.order
  obtain ⟨a,b,r⟩ := g.start
  have n := g.nn
  by_cases p : η=0
  · rw [show h=0 by grind]
    exact left
  obtain ⟨k,t0,t1,eq⟩ := qInterp (show 0 < η by grind) lo hi
  let E := fun x => lowEnd σ e U x σ
  let J := fun x => firstDue D σ x
  have edge : E η+η ≤ E 0 := by
    have i : (U+η)/(2*σ-e)*(2*σ-e)=U+η := Rat.div_mul_cancel (by grind)
    have j : (U+0)/(2*σ-e)*(2*σ-e)=U+0 := Rat.div_mul_cancel (by grind)
    have t := Rat.mul_le_mul_of_nonneg_left g.top n
    unfold E lowEnd
    exact canR b (by grind)
  have me : mix k (E 0) (E η) = E h := by
    rw [←eq]
    unfold E lowEnd mix
    simp only [Rat.div_def]
    grind
  have mj : mix k (J 0) (J η) = J h := by
    unfold J firstDue mix at *
    grind
  have pp : 0 < J 0 := by unfold J firstDue; grind
  have ph : 0 < J h := by unfold J firstDue; grind
  have ee : 0 < E η := by
    have w : σ ≤ E η := (g.window n Rat.le_refl Rat.le_refl u).2.2.1
    grind
  have pe : 0 < E η-σ+J η := by
    have w : σ ≤ E η := (g.window n Rat.le_refl Rat.le_refl u).2.2.1
    unfold J firstDue; grind
  have w := g.window n Rat.le_refl Rat.le_refl u
  have endA : 0 < 1-σ-e := by
    have w' : E η ≤ 1-σ-e := w.2.2.2.1
    grind
  have endB : 0 < 1-σ-e-D := by
    have w' : E η-σ+J η ≤ 1-σ-e-D := w.2.2.2.2.2
    grind
  have l : Falling k (E h-σ+J h) (E 0-σ+J 0) (E η-σ+J η) :=
    ⟨pe,by unfold J firstDue; grind,by unfold mix at *; grind⟩
  have d : Along k (J h) (J 0) (J η) :=
    ⟨by grind,by grind,by unfold J firstDue; grind,by grind⟩
  exact c.between t0 t1 (show Falling k (E h) (E 0) (E η) from ⟨ee,by grind,by grind⟩)
    (fallStay _ endA) l (fallStay _ endB) d mj (Rat.le_of_lt a)
    Rat.le_refl (by grind) (flatBlend _ _) left right

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Near.byLoss
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Near.window
