/- Derived from NearWidth.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760NearRange
noncomputable section
open Classical Private617
namespace FixGraph.Front.Extension
open Replacement Inversion
set_option maxHeartbeats 4500000
set_option maxRecDepth 64000

variable {σ e U η D B h z : Rat} {s : Seven} {c : Curve}

theorem Near.byWidth (g : Near σ e U η D B) (lo : 0 ≤ h) (hi : h ≤ η)
    (atB : B/2 ≤ c.corner) (sz : σ ≤ z) (bz : z ≤ B/2)
    (left : atLow c s σ e U D σ h) (right : atLow c s σ e U D (B/2) h) :
    atLow c s σ e U D z h := by
  by_cases u : σ=B/2
  · rw [show z=σ by grind]; exact left
  obtain ⟨k,t0,t1,eq⟩ := qInterp (show σ < B/2 by grind) sz bz
  let E := fun x => lowEnd σ e U h x
  let H := fun x : Rat => 1-x-e
  let J := fun x => firstDue D x h
  let a := B/2
  have up : σ ≤ a := g.order
  obtain ⟨pa,pd,ze,eh,dl,li⟩ := g.window lo hi up Rat.le_refl
  have ee : 0 < E a := by change a ≤ E a at ze; grind
  have hh : 0 < H a := by change E a ≤ H a at eh; grind
  have la : 0 < E a-a+J a := by
    change J a ≤ E a-a+J a at dl
    change 0 < J a at pd
    grind
  have lb : 0 < H a-D := by
    change E a-a+J a ≤ H a-D at li
    grind
  have pσ := g.start.1
  have p := g.pay
  have aff (b : Rat) : Falling k (b-z) (b-σ) (b-a) ↔ 0 < b-a := by
    exact ⟨fun q => q.pos,fun q => ⟨q,by grind,by unfold mix a at *; grind⟩⟩
  have i : Falling k (E z) (E σ) (E a) := (aff _).mpr ee
  have j : Falling k (H z) (H σ) (H a) := ⟨hh,by unfold H; grind,by rw [←eq]; unfold H mix a; grind⟩
  have v : Falling k (E z-z+J z) (E σ-σ+J σ) (E a-a+J a) := by
    refine ⟨la,?_,?_⟩
    · unfold E J lowEnd firstDue; grind
    · rw [←eq]; unfold E J lowEnd firstDue mix a; grind
  have w : Falling k (H z-D) (H σ-D) (H a-D) := by
    refine ⟨lb,?_,?_⟩
    · unfold H; grind
    · rw [←eq]; unfold H mix a; grind
  have de : mix k (J σ) (J a)=J z := by rw [←eq]; unfold J firstDue mix a; grind
  have d : Along k (J z) (J σ) (J a) :=
    ⟨by unfold J firstDue; grind,by unfold J firstDue; grind,by unfold J firstDue; grind,by grind⟩
  exact c.between t0 t1 i j v w d de (Rat.le_of_lt pσ) up atB eq left right

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Near.byWidth
