/- Derived from AssignPoint.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760AssignQuote
noncomputable section
open Classical Private617
namespace FixGraph.Front.Inversion
open FixGraph.Front.Replacement
set_option maxHeartbeats 6200000
set_option maxRecDepth 62000

variable {s : Seven} {U e eta high K Q land a C W : Rat}
variable {E d y extra m : Rat}

def Seven.dark (s : Seven) := s.A+s.B+s.C+s.F

theorem Seven.balanced (s : Seven) (pm : 0 < m) (py : 0 < y) :
    s.cost m m m m m y = s.dark/m+(1/y)*s.light := by
  have e : m/(m*m)=1/m := by
    have p := Rat.mul_pos pm pm
    have h : (1/m)*(m*m)=m := by rw [←Rat.mul_assoc,Rat.div_mul_cancel (by grind),Rat.one_mul]
    have g : m/(m*m)*(m*m)=m := Rat.div_mul_cancel (by grind)
    exact Rat.le_antisymm (canR p (by grind)) (canR p (by grind))
  have f : m/m=1 := by
    have h : m/m*m=m := Rat.div_mul_cancel (by grind)
    exact Rat.le_antisymm (canR pm (by grind)) (canR pm (by grind))
  rw [s.separate m m m m m y pm pm py]
  unfold Seven.dark Seven.light Seven.main Seven.tail
  rw [e,f,Rat.div_def (s.A+s.B+s.C+s.F),Rat.div_def 1 m]
  grind

theorem middlePass {v r : Rat} (pd : 0 < d) (pm : 0 < m) (pe : 0 < E)
    (dm : d ≤ m) (sq : d*E ≤ m*m) (pv : 0 ≤ v) (pr : 0 ≤ r)
    (ok : v/E+r < d) : v/m+r < m := by
  have vm : v/m*m=v := Rat.div_mul_cancel (by grind)
  have ve : v/E*E=v := Rat.div_mul_cancel (by grind)
  have pv' : 0 ≤ v/E := canR pe (by grind)
  have a := Rat.mul_le_mul_of_nonneg_left sq pv'
  have b := Rat.mul_le_mul_of_nonneg_right dm (Rat.mul_nonneg pr (Rat.le_of_lt pm))
  have c := (Rat.mul_lt_mul_right (Rat.mul_pos pm pm)).mpr ok
  have k := congrArg (fun t => t*d) ve
  have l := congrArg (fun t => t*d) vm
  apply Classical.byContradiction
  intro no
  have bad := Rat.mul_le_mul_of_nonneg_right (show m ≤ v/m+r by grind)
    (Rat.le_of_lt (Rat.mul_pos pd pm))
  grind

theorem SevenCaps.midDirect
    (h : SevenCaps s U e eta high K Q land a C W true)
    (pd : 0 < d) (de : d ≤ E) (py : 0 < y) (ex : 0 ≤ extra)
    (test : (C-W)/E+W/min y E+extra < d) :
    let m := (d+E)/2
    s.cost m m m m m y+extra < m := by
  intro m
  have eq : m*2=d+E := Rat.div_mul_cancel (by grind)
  have pm : 0 < m := by grind
  have pe : 0 < E := by grind
  have ns : 0 ≤ s.light := by have := s.px; have := s.py; have := s.pz; unfold Seven.light; grind
  have nd : 0 ≤ s.dark := by
    have := s.pa; have := s.pb; have := s.pc; have := s.pf
    unfold Seven.dark
    grind
  have c : E*(s.dark/E)+s.light ≤ C := by
    rw [Rat.mul_comm E,Rat.div_mul_cancel (by grind)]
    have t := h.total
    unfold Seven.dark Seven.light
    unfold Seven.weight at t
    grind
  have cost := directPrice pe py ns h.light c
  have py' : 0 ≤ 1/y := by
    rw [Rat.div_def,Rat.one_mul]
    exact Rat.le_of_lt (Rat.inv_pos.mpr py)
  rw [s.balanced pm py,Rat.add_assoc]
  have sq : d*E ≤ m*m := by
    have := qSquare (m-d)
    have e := congrArg (fun t => d*t) eq
    grind
  apply middlePass pd pm pe (by grind) sq nd
  · have := Rat.mul_nonneg py' ns
    grind
  grind

theorem SevenCaps.assigned
    (h : SevenCaps s U e eta high K Q land a C W true)
    (pd : 0 < d) (de : d ≤ E) (py : 0 < y) (ex : 0 ≤ extra)
    (test : AssignQuote U e eta high K Q land a C W d E y extra) :
    let m := (d+E)/2
    s.cost E E E E d y+extra < d ∧ s.cost m m m m m y+extra < m := by
  intro m
  have pe : 0 < E := by grind
  rcases test with direct|⟨mid,t,pt,ht,ok,pass⟩
  · exact ⟨h.base pd py de de pe Rat.le_refl Rat.le_refl Rat.le_refl direct,
      h.midDirect pd de py ex direct⟩
  have eq : m*2=d+E := Rat.div_mul_cancel (by grind)
  have pm : 0 < m := by grind
  refine ⟨?_,h.base pm py Rat.le_refl Rat.le_refl pm Rat.le_refl Rat.le_refl Rat.le_refl mid⟩
  have p : SevenRates E E E E d t t (t*E) :=
    ⟨pe,pe,pe,pe,pd,by grind,by grind,Rat.mul_pos pt pe,Rat.le_refl,Rat.le_refl,ok,ok⟩
  have b := h.weighted p py (q:=1) (by grind)
    (Rat.mul_pos pt (show 0 < 2-t by grind)) (by unfold sq; grind)
  have e' (j : Rat) : soloTier U e eta high K Q land a t t (t*(2-t)) j =
      ownTier U e eta high K Q land a t j := by
    dsimp only [soloTier,ownTier]
    rw [show 1+t+t*(K-2)+j+Q=1+t*(K-1)+j+Q by grind]
    grind
  simp only [if_true,e'] at b
  grind

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.SevenCaps.assigned
