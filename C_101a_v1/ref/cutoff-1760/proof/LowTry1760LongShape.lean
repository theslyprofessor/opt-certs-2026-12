/- Derived from LongShape.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760LongLine
import LowTry1760TermBounds

noncomputable section
open Classical Private617
namespace FixGraph.Front.Extension
open Replacement Inversion
set_option maxHeartbeats 4500000
set_option maxRecDepth 64000

structure Shape (b V X T M A h m z t d : Rat) : Prop where
  pM : 0 < M
  pT : 0 < T
  pX : 0 < X
  ph : 0 < h
  top : h ≤ m
  cap : m ≤ M
  vb : V < b
  wide : V ≤ z
  pos : 0 ≤ t
  eqn : h*t=d
  ratio : M*T=A
  lim : h*t ≤ A
  first : b-t ≤ z
  old : V < b-T → Chord b T (b-V) V z t
  new : b-V < X ∧ V < b-T → Chord b T X V z t

theorem makeShape {v : Row} {e h m z d : Rat} (g : ZeroGuards v e)
    (data : PrefixData v e h m z d) (wide : v.V < z) (pos : 0 < h) :
    Shape (1-(v.m+e)/2) v.V (1-v.V-v.p) (v.a/v.m) v.m v.a h m z (d/h) d := by
  let b := 1-(v.m+e)/2
  let X := 1-v.V-v.p
  let T := v.a/v.m
  let t := d/h
  have pm := g.mass
  have pt : 0 < T := by
    unfold T; rw [Rat.div_def]
    exact Rat.mul_pos g.pos (Rat.inv_pos.mpr pm)
  have ratio : v.m*T=v.a := by
    rw [Rat.mul_comm]
    exact Rat.div_mul_cancel (by grind)
  have hd : h*t=d := by
    rw [Rat.mul_comm]
    exact Rat.div_mul_cancel (by grind)
  have nt : 0 ≤ t := by
    apply canR pos
    rw [Rat.zero_mul,Rat.mul_comm t h,hd]
    exact data.lo
  have pay : 1-e/2-h/2-t ≤ z := by
    have q := data.long wide
    rw [←hd] at q
    exact canR pos (by grind)
  have ht := data.cap
  rw [←hd] at ht
  have hm := Rat.le_trans data.top data.bound
  have first : b-t ≤ z := by unfold b; grind
  have go (S : Rat) (dec : v.V < b-T) (inc : T < S)
      (s : v.m*T ≤ S*(2-2*v.V-2*S-e)) : Chord b T S v.V z t := by
    refine ⟨first,Rat.le_of_lt wide,inc,dec,?_⟩
    intro l r
    exact longChord (show h*t ≤ v.m*T by rw [ratio]; exact ht) hm pay s l r (by grind) inc
  refine ⟨pm,pt,g.pV,pos,data.top,data.bound,g.below,Rat.le_of_lt wide,nt,hd,ratio,ht,first,?_,?_⟩
  · intro c
    change v.V < b-T at c
    have step := Rat.mul_le_mul_of_nonneg_left (show T ≤ b-v.V by grind) (Rat.le_of_lt pm)
    apply go (b-v.V) c (by grind)
    unfold b at *
    grind
  · intro c
    change b-v.V<X ∧ v.V < b-T at c
    apply go X c.2 (by grind)
    rw [ratio]
    have q := g.testV
    have y := Rat.mul_nonneg g.e0 (Rat.le_of_lt g.pV)
    unfold X
    grind

variable {b V X T M A h m z t d w R Y : Rat}

theorem Shape.linear (f : Shape b V X T M A h m z t d)
    {a D : Rat} (pa : 0 ≤ a) (pd : 0 ≤ D)
    (vw : w < V) (wide : z-w ≤ Y)
    (pay : 1-R*t ≤ (a+D*t)*(z-w)) :
    h ≤ d*R+Y*(a*m+D*d) := by
  have ww := f.wide
  have x := Rat.mul_le_mul_of_nonneg_right pay (Rat.le_of_lt f.ph)
  have y := Rat.mul_le_mul_of_nonneg_left wide
    (show 0 ≤ h*(a+D*t) by
      have p := Rat.mul_nonneg pd f.pos
      exact Rat.mul_nonneg (Rat.le_of_lt f.ph) (by grind))
  have q := Rat.mul_le_mul_of_nonneg_left f.top (Rat.mul_nonneg pa (show 0 ≤ Y by grind))
  rw [←f.eqn]
  grind

theorem Shape.paid (f : Shape b V X T M A h m z t d)
    {g k C : Rat} (p : 0 < g)
    (ww : w < V) (wide : z-w ≤ Y)
    (kc : h*k ≤ g*C) (kn : 0 ≤ k)
    (pay : g*(1-R*t) ≤ k*(z-w)) :
    h ≤ d*R+Y*C := by
  have hh := Rat.le_of_lt f.ph
  have x := Rat.mul_le_mul_of_nonneg_right pay hh
  have y := Rat.mul_le_mul_of_nonneg_left wide (Rat.mul_nonneg hh kn)
  have ww' := f.wide
  have q := Rat.mul_le_mul_of_nonneg_right kc (show 0 ≤ Y by grind)
  rw [←f.eqn]
  apply canR p
  grind

theorem Shape.fullPrice (f : Shape b V X T M A h m z t d)
    {S C : Rat} (pr : 0 ≤ R) (pc : 0 ≤ C) (ww : w < V) (wide : z-w ≤ Y)
    (c : Chord b T S V z t)
    (base : M ≤ C*(b-w)) (k1 : M*(1-R*T) ≤ C*(b-T-w))
    (k2 : A*(1-R*S) ≤ C*S*(V-w)) :
    h ≤ d*R+Y*C := by
  by_cases sm : t ≤ T
  · have pay := lineInitial (a:=C) (d:=0) (R:=R) f.pos f.pT sm f.first pc
      (Rat.le_refl) base (by grind)
    have q := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans f.top f.cap) pc
    exact f.paid f.pM ww wide (k:=C) q pc (by grind)
  have pt := f.pT
  have nn := Rat.mul_nonneg pc f.pos
  have pa := Rat.mul_pos f.pM pt
  rw [f.ratio] at pa
  have k := Rat.mul_le_mul_of_nonneg_right k1 (Rat.le_of_lt pt)
  have first : A*(1-R*T) ≤ (0+C*T)*(b-T-w) := by rw [←f.ratio]; grind
  have pay := c.half pt (Rat.le_of_lt ww) Rat.le_refl pc (Rat.le_of_lt pa) pr (by grind)
    first (by grind)
  have q := Rat.mul_le_mul_of_nonneg_right f.lim pc
  exact f.paid pa ww wide (k:=C*t) (by grind) nn (by grind)

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Shape.fullPrice
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.makeShape
