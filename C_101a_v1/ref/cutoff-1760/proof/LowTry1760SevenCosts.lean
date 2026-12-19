/- Derived from SevenCosts.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760Seven
import LowTry1760SpecialPrice
noncomputable section
open Classical Private617
namespace FixGraph.Front.Inversion
open FixGraph.Front.Replacement
set_option maxHeartbeats 5200000
set_option maxRecDepth 62000

def Seven.main (s : Seven) (E H EL HD d : Rat) :=
  s.A*(1/E)+s.B*(1/H)+s.C*(d/(EL*H))+s.F*(d/(HD*H))

def Seven.tail (s : Seven) (EL HD d : Rat) :=
  s.X+s.Y*(d/EL)+s.Z*(d/HD)

theorem Seven.separate (s : Seven) (E H EL HD d y : Rat)
    (pl : 0 < EL) (pd : 0 < HD) (py : 0 < y) :
    s.cost E H EL HD d y=s.main E H EL HD d+(1/y)*s.tail EL HD d := by
  have k (x : Rat) (px : 0 < x) : d/(x*y)=(d/x)*(1/y) := by
    have e : d/(x*y)*(x*y)=d := Rat.div_mul_cancel (by have := Rat.mul_pos px py; grind)
    have t : (d/x)*(1/y)*(x*y)=d := by
      rw [show (d/x)*(1/y)*(x*y)=(d/x*x)*(1/y*y) by grind,
        Rat.div_mul_cancel (by grind),Rat.div_mul_cancel (by grind),Rat.mul_one]
    exact Rat.le_antisymm (canR (Rat.mul_pos px py) (by rw [e,t]; exact Rat.le_refl))
      (canR (Rat.mul_pos px py) (by rw [e,t]; exact Rat.le_refl))
  unfold Seven.cost Seven.main Seven.tail
  rw [k EL pl,k HD pd]
  grind

variable {E H EL HD d y t u w j : Rat}

structure SevenRates (E H EL HD d t u w : Rat) : Prop where
  pE : 0 < E
  pH : 0 < H
  pL : 0 < EL
  pD : 0 < HD
  pd : 0 < d
  pt : 0 ≤ t ∧ t ≤ 1
  pu : 0 ≤ u ∧ u ≤ 1
  pw : 0 < w
  rt : w ≤ t*E
  ru : w ≤ u*H
  lt : d ≤ t*EL
  lu : d ≤ u*HD

private theorem sharedPay {w d t R u H : Rat}
    (pw : 0 < w) (pR : 0 < R) (pH : 0 < H) (pt : 0 ≤ t)
    (r : w ≤ u*H) (l : d ≤ t*R) :
    w*(d/(R*H)) ≤ t*u := by
  have a := Rat.mul_le_mul_of_nonneg_left l (Rat.le_of_lt pw)
  have b := Rat.mul_le_mul_of_nonneg_right r (Rat.mul_nonneg pt (Rat.le_of_lt pR))
  apply canR (Rat.mul_pos pR pH)
  rw [Rat.mul_assoc,Rat.div_mul_cancel (by have := Rat.mul_pos pR pH; grind)]
  grind

theorem SevenRates.heavy (h : SevenRates E H EL HD d t u w) (s : Seven) :
    w*s.main E H EL HD d ≤ s.weight t u 0 := by
  have e : w*(1/E) ≤ t := by
    apply canR h.pE
    rw [Rat.mul_assoc,Rat.div_mul_cancel (by have := h.pE; grind),Rat.mul_one]
    exact h.rt
  have f : w*(1/H) ≤ u := by
    apply canR h.pH
    rw [Rat.mul_assoc,Rat.div_mul_cancel (by have := h.pH; grind),Rat.mul_one]
    exact h.ru
  have a := Rat.mul_le_mul_of_nonneg_left e s.pa
  have b := Rat.mul_le_mul_of_nonneg_left f s.pb
  have c := Rat.mul_le_mul_of_nonneg_left (sharedPay h.pw h.pL h.pH h.pt.1 h.ru h.lt) s.pc
  have k := Rat.mul_le_mul_of_nonneg_left (sharedPay h.pw h.pD h.pH h.pu.1 h.ru h.lu) s.pf
  unfold Seven.main Seven.weight
  grind

theorem SevenRates.light (h : SevenRates E H EL HD d t u w) (s : Seven) :
    0 ≤ s.tail EL HD d ∧ s.tail EL HD d ≤ s.X+s.Y*t+s.Z*u ∧ s.X+s.Y*t+s.Z*u ≤ s.light := by
  have a := Rat.mul_le_mul_of_nonneg_left ((divRight h.pL).mpr h.lt) s.py
  have b := Rat.mul_le_mul_of_nonneg_left ((divRight h.pD).mpr h.lu) s.pz
  have p := Rat.mul_le_mul_of_nonneg_left h.pt.2 s.py
  have q := Rat.mul_le_mul_of_nonneg_left h.pu.2 s.pz
  have z : 0 ≤ d/EL := by
    rw [Rat.div_def]
    exact Rat.le_of_lt (Rat.mul_pos h.pd (Rat.inv_pos.mpr h.pL))
  have r : 0 ≤ d/HD := by
    rw [Rat.div_def]
    exact Rat.le_of_lt (Rat.mul_pos h.pd (Rat.inv_pos.mpr h.pD))
  have x := Rat.mul_nonneg s.py z
  have y := Rat.mul_nonneg s.pz r
  have m := s.px
  unfold Seven.tail Seven.light
  grind

theorem SevenRates.total (h : SevenRates E H EL HD d t u w) (s : Seven) (pj : 0 ≤ j) :
    w*s.main E H EL HD d+j*s.tail EL HD d ≤ s.weight t u j := by
  have a := h.heavy s
  have b := Rat.mul_le_mul_of_nonneg_left (h.light s).2.1 pj
  unfold Seven.weight at a ⊢
  grind

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.SevenRates.total
