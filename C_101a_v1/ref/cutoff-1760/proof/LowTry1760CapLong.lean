/- Derived from CapLong.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760CapBasics
noncomputable section
open Classical Private617
namespace FixGraph.Front.Replacement
set_option maxHeartbeats 3600000
set_option maxRecDepth 60000

/-- Put t=a/h, h>0. At t up to H the guard supplies a lower chord for z.
This proof uses only (M-h) H ≥ (M-h) t and h t ≤ A. -/
theorem longChord {M e V H z h t T : Rat}
    (ht : h*t ≤ M*T) (hm : h ≤ M)
    (pay : 1-e/2-h/2-t ≤ z)
    (test : M*T ≤ H*(2-2*V-2*H-e))
    (l : T ≤ t) (r : t ≤ H) (p : 0 < H) (s : T < H) :
    ∃ u : Rat, 0 ≤ u ∧ u ≤ 1 ∧ mix u T H = t ∧
      mix u (1-(M+e)/2-T) V ≤ z := by
  obtain ⟨u,lo,hi,te⟩ := qInterp s l r
  refine ⟨u,lo,hi,te,canR p ?_⟩
  have a := Rat.mul_le_mul_of_nonneg_left r (show 0 ≤ M-h by grind)
  have b := Rat.mul_le_mul_of_nonneg_left test lo
  have c := Rat.mul_le_mul_of_nonneg_right pay (Rat.le_of_lt p)
  rw [←te] at a ht c
  unfold mix at *
  grind

private theorem lowRatio {b t R c : Rat}
    (lim : t ≤ R) (nn : 0 ≤ t) (p : 0 < R) (u : 0 ≤ c)
    (a : 1 ≤ c*b) (v : 1 ≤ c*(1+R)*(b-R)) :
    1 ≤ c*(1+t)*(b-t) := by
  obtain ⟨k,l,h,d⟩ := qInterp p nn lim
  have f := blendCap l h (show 1 ≤ 1+R by grind) (show b-R ≤ b by grind)
    u (show 1 ≤ c*1*b by grind) v
  rw [←d]
  unfold mix at *
  grind

private theorem capFromRatio {h t a m z c : Rat}
    (nh : 0 ≤ h) (top : h ≤ m) (ta : h*t=a)
    (nz : 0 ≤ z) (u : 0 ≤ c)
    (enough : 1 ≤ c*(1+t)*z) : h ≤ z*(c*(a+m)) := by
  have l := Rat.mul_le_mul_of_nonneg_right enough nh
  have t0 := Rat.mul_le_mul_of_nonneg_left top (Rat.mul_nonneg nz u)
  rw [←ta]
  grind

/-- The case b−A/M>V. The envelope height H is b−V on the old
branch and 1−V−p on the strengthened branch. -/
theorem longImproved {h m a M A V z e C c T H b : Rat}
    (zp : 0 ≤ z) (wide : V < z)
    (pos : 0 < h) (top : h ≤ m) (limit : m ≤ M)
    (na : 0 ≤ a) (cap : a ≤ A)
    (ratio : M*T=A) (pt : 0 < T) (st : T < H)
    (be : b=1-(M+e)/2)
    (first : V < b-T) (hTest : M*T ≤ H*(2-2*V-2*H-e))
    (cp : 0 ≤ C) (u : 0 ≤ c)
    (p0 : 1 ≤ c*b)
    (p1 : 1 ≤ c*(1+T)*(b-T)) (p2 : 1 ≤ c*(1+H)*V)
    (k1 : M ≤ C*(b-T)) (k2 : A ≤ C*H*V)
    (pay : h*(1-e/2-h/2-z) ≤ a) :
    h ≤ z*C ∧ h ≤ z*(c*(a+m)) := by
  let t := a/h
  have ta : h*t=a := by
    rw [Rat.mul_comm]
    exact Rat.div_mul_cancel (by grind)
  have nt : 0 ≤ t := by
    apply canR pos
    rw [Rat.zero_mul,Rat.mul_comm t h,ta]
    exact na
  have price : 1-e/2-h/2-t ≤ z := by
    apply canR pos
    rw [←ta] at pay
    grind
  have ht : h*t ≤ M*T := by rw [ta,ratio]; exact cap
  have hm : h ≤ M := Rat.le_trans top limit
  by_cases l : t ≤ T
  · have y : b-t ≤ z := by grind
    have q := lowRatio l nt pt u p0 p1
    have eqn := Rat.mul_le_mul_of_nonneg_left y
      (Rat.mul_nonneg u (show 0 ≤ 1+t by grind))
    have k := Rat.mul_le_mul_of_nonneg_left (show b-T ≤ z by grind) cp
    exact ⟨by grind,capFromRatio (Rat.le_of_lt pos) top ta zp u (Rat.le_trans q eqn)⟩
  by_cases r : H ≤ t
  · have y := Rat.mul_le_mul_of_nonneg_left r (Rat.le_of_lt pos)
    have ph : 0 < H := by grind
    have big := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt wide)
      (Rat.mul_nonneg u (show 0 ≤ 1+H by grind))
    have more := Rat.mul_le_mul_of_nonneg_right r (Rat.mul_nonneg u zp)
    have last := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt wide)
      (Rat.mul_nonneg cp (Rat.le_of_lt ph))
    exact ⟨canR ph (by grind),capFromRatio (Rat.le_of_lt pos) top ta zp u (by grind)⟩
  obtain ⟨x,x0,x1,tx,bz⟩ := longChord ht hm price hTest
    (show T≤t by grind) (show t≤H by grind) (by grind) st
  rw [←be] at bz
  have k := Rat.mul_le_mul_of_nonneg_right k1 (Rat.le_of_lt pt)
  have d : A ≤ C*T*(b-T) := by grind
  have kc := blendCap x0 x1 (Rat.le_of_lt st) (Rat.le_of_lt first) cp d k2
  rw [tx] at kc
  have v := Rat.mul_le_mul_of_nonneg_left bz (Rat.mul_nonneg cp nt)
  have g := blendCap x0 x1 (show 1+T ≤ 1+H by grind) (Rat.le_of_lt first) u p1 p2
  have tx' : mix x (1+T) (1+H) = 1+t := by unfold mix at *; grind
  rw [tx'] at g
  have f := Rat.mul_le_mul_of_nonneg_left bz (Rat.mul_nonneg u (show 0 ≤ 1+t by grind))
  have cost : 1 ≤ c*(1+t)*z := by
    rw [show mix x 1 1=1 by unfold mix; grind] at g
    exact Rat.le_trans g f
  rw [show mix x A A=A by unfold mix; grind] at kc
  exact ⟨canR (show 0<t by grind) (by grind),capFromRatio (Rat.le_of_lt pos) top ta zp u cost⟩

theorem longOrdinary {h m a M A V z e C c T b : Rat}
    (zp : 0 ≤ z) (wide : V < z)
    (pos : 0 < h) (top : h ≤ m) (limit : m ≤ M)
    (na : 0 ≤ a) (cap : a ≤ A)
    (ratio : M*T=A) (pt : 0 < T) (vb : V < b)
    (be : b=1-(M+e)/2)
    (cp : 0 ≤ C) (u : 0 ≤ c)
    (p0 : 1 ≤ c*b) (p2 : 1 ≤ c*(1+(b-V))*V)
    (ks : V < b-T → M ≤ C*(b-T) ∧ A ≤ C*(b-V)*V)
    (kd : ¬V < b-T → M ≤ C*V)
    (pay : h*(1-e/2-h/2-z) ≤ a) :
    h ≤ z*C ∧ h ≤ z*(c*(a+m)) := by
  have high : 1 ≤ c*(1+(b-V))*(b-(b-V)) := by
    rw [show b-(b-V)=V by grind]; exact p2
  have p : 0 < b-V := by grind
  by_cases pr : V < b-T
  · have step := lowRatio (show T ≤ b-V by grind) (Rat.le_of_lt pt) p u p0 high
    have test : M*T ≤ (b-V)*(2-2*V-2*(b-V)-e) := by
      have h0 := Rat.mul_le_mul_of_nonneg_left (show T ≤ b-V by grind)
        (show 0 ≤ M by grind)
      rw [be] at *
      grind
    exact longImproved zp wide pos top limit na cap ratio pt (by grind)
      be pr test cp u p0 step p2 (ks pr).1 (ks pr).2 pay
  have cost := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt wide) cp
  refine ⟨by have := kd pr; grind,?_⟩
  let t := a/h
  have ta : h*t=a := by
    rw [Rat.mul_comm]
    exact Rat.div_mul_cancel (by grind)
  have nt : 0 ≤ t := by
    apply canR pos
    rw [Rat.zero_mul,Rat.mul_comm t h,ta]
    exact na
  have price : 1-e/2-h/2-t ≤ z := by
    apply canR pos
    rw [←ta] at pay
    grind
  apply capFromRatio (Rat.le_of_lt pos) top ta zp u
  by_cases sm : t ≤ b-V
  · have q := lowRatio sm nt p u p0 high
    have more := Rat.mul_le_mul_of_nonneg_left (show b-t ≤ z by grind)
      (Rat.mul_nonneg u (show 0 ≤ 1+t by grind))
    exact Rat.le_trans q more
  · have q := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt wide)
      (Rat.mul_nonneg u (show 0 ≤ 1+(b-V) by grind))
    have more := Rat.mul_le_mul_of_nonneg_right (show b-V ≤ t by grind) (Rat.mul_nonneg u zp)
    grind

end FixGraph.Front.Replacement
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.longImproved
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.longOrdinary
