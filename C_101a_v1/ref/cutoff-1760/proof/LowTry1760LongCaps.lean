/- Derived from LongCaps.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760LongShape

noncomputable section
open Classical Private617
namespace FixGraph.Front.Extension
open Replacement Inversion
set_option maxHeartbeats 4500000
set_option maxRecDepth 64000

def tailPrice (b w R z : Rat) := max 0 (1-R*(b-z))/(z-w)
def tallCap (b V X T M A w R : Rat) :=
  let far := tailPrice b w R
  if b-V<X ∧ V < b-T then max (M*far (b-T)) (A*max 0 (1/X-R)/(V-w))
  else if V < b-T then max (A*far V/(b-V)) (M*far (b-T)) else M*far V

def tallUnit (b V X T w R : Rat) :=
  let far := tailPrice b w R
  if b-V<X ∧ V < b-T then max (far (b-T)/(1+T)) (max 0 (1-R*X)/(1+X)/(V-w))
  else far V/(1+b-V)

variable {b V X T M A h m z t d w R Y C : Rat}

theorem tailScaled {x : Rat} (pw : w < z) (pm : 0 ≤ M) (r : M*tailPrice b w R z ≤ x) :
    M*(1-R*(b-z)) ≤ x*(z-w) := by
  have u := scaledDiv (show 0 < z-w by grind) r
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (maxBoth _ _).2 pm) u

theorem tailBare {x : Rat} (pw : w < z) (r : tailPrice b w R z ≤ x) :
    1-R*(b-z) ≤ x*(z-w) := by
  have u := (divRight (show 0 < z-w by grind)).mp r
  exact Rat.le_trans (maxBoth _ _).2 u

theorem Shape.absCap (f : Shape b V X T M A h m z t d)
    (pr : 0 ≤ R) (ww : w < V) (wide : z-w ≤ Y)
    (start : M/(b-w) ≤ C)
    (cap : tallCap b V X T M A w R ≤ C) : 0 ≤ C ∧ h ≤ d*R+Y*C := by
  let far := tailPrice b w R
  have vb := f.vb
  have pos := f.pM
  have x := f.pX
  have a := Rat.mul_pos pos f.pT
  rw [f.ratio] at a
  have base := (divRight (show 0 < b-w by grind)).mp start
  have pc : 0 ≤ C := canR (show 0 < b-w by grind) (by grind)
  refine ⟨pc,?_⟩
  dsimp only [tallCap] at cap
  by_cases br : b-V<X ∧ V < b-T
  · rw [if_pos br] at cap
    obtain ⟨k,l⟩ := maxBoth (M*far (b-T)) (A*max 0 (1/X-R)/(V-w))
    have s := tailScaled (show w < b-T by grind) (Rat.le_of_lt pos) (Rat.le_trans k cap)
    have u := (divRight (show 0 < V-w by grind)).mp (Rat.le_trans l cap)
    have v := Rat.mul_le_mul_of_nonneg_left (maxBoth 0 (1/X-R)).2 (Rat.le_of_lt a)
    have y := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans v u) (Rat.le_of_lt x)
    have xx : 1/X*X=1 := Rat.div_mul_cancel (by grind)
    have q := congrArg (fun r => A*r) xx
    exact f.fullPrice pr pc ww wide (f.new br) base (by grind) (by grind)
  rw [if_neg br] at cap
  by_cases edge : V < b-T
  · rw [if_pos edge] at cap
    obtain ⟨k,l⟩ := maxBoth (A*far V/(b-V)) (M*far (b-T))
    have s := tailScaled (show w < b-T by grind) (Rat.le_of_lt pos) (Rat.le_trans l cap)
    have u := (divRight (show 0 < b-V by grind)).mp (Rat.le_trans k cap)
    have v := tailScaled ww (Rat.le_of_lt a) u
    exact f.fullPrice pr pc ww wide (f.old edge) base (by grind) v
  rw [if_neg edge] at cap
  have s := tailScaled ww (Rat.le_of_lt pos) cap
  have q := lineBasic (a:=C) (d:=0) (R:=R) f.pos vb (Rat.le_of_lt ww) f.wide f.first pc
    Rat.le_refl (Rat.le_of_lt pos) pr base (by grind)
  have h0 := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans f.top f.cap) pc
  exact f.paid pos ww wide (k:=C) h0 pc (by grind)

theorem Shape.unitCap (f : Shape b V X T M A h m z t d)
    (pr : 0 ≤ R) (ww : w < V) (wide : z-w ≤ Y)
    (start : 1/(b-w) ≤ C)
    (cap : tallUnit b V X T w R ≤ C) : 0 ≤ C ∧ h ≤ d*R+Y*(C*(d+m)) := by
  let far := tailPrice b w R
  have vb := f.vb
  have x := f.pX
  have pt := f.pT
  have base := (divRight (show 0 < b-w by grind)).mp start
  have pc : 0 ≤ C := canR (show 0 < b-w by grind) (by grind)
  refine ⟨pc,?_⟩
  rw [show C*(d+m) = C*m+C*d by grind]
  apply f.linear pc pc ww wide
  dsimp only [tallUnit] at cap
  by_cases br : b-V<X ∧ V < b-T
  · rw [if_pos br] at cap
    obtain ⟨k,l⟩ := maxBoth (far (b-T)/(1+T)) (max 0 (1-R*X)/(1+X)/(V-w))
    have s := tailBare (show w < b-T by grind)
      ((divRight (show 0 < 1+T by grind)).mp (Rat.le_trans k cap))
    have u := unitDiv (show 0 < V-w by grind) (show 0 < 1+X by grind) (Rat.le_trans l cap)
    have z0 := (maxBoth 0 (1-R*X)).2
    have y := (f.new br).all f.pos pt (Rat.le_of_lt ww) pc pc
      (show (0:Rat) ≤ 1 by decide +kernel) pr base (by grind) (by grind)
    rwa [Rat.one_mul] at y
  rw [if_neg br] at cap
  have s := tailBare ww ((divRight (show 0 < 1+b-V by grind)).mp cap)
  have y := lineBasic f.pos vb (Rat.le_of_lt ww) f.wide f.first pc pc
    (show (0:Rat) ≤ 1 by decide +kernel) pr base (by grind)
  rwa [Rat.one_mul] at y

theorem Shape.affineCap (f : Shape b V X T M A h m z t d) {a : Rat}
    (pr : 0 ≤ R) (ww : w < V) (wide : z-w ≤ Y) (pc : 0 ≤ C)
    (start : 1/(b-w) = a)
    (cap : (tailPrice b w R V-a)/(b-V) ≤ C) :
    0 ≤ a ∧ h ≤ d*R+Y*(a*m+C*d) := by
  have vb := f.vb
  have base := (divRight (show 0 < b-w by grind)).mp (show 1/(b-w) ≤ a by rw [start]; exact Rat.le_refl)
  have pa : 0 ≤ a := canR (show 0 < b-w by grind) (by grind)
  refine ⟨pa,f.linear pa pc ww wide ?_⟩
  have q := (divRight (show 0 < b-V by grind)).mp cap
  have s := tailBare ww (show tailPrice b w R V ≤ a+C*(b-V) by grind)
  have y := lineBasic f.pos vb (Rat.le_of_lt ww) f.wide f.first pa pc
    (show (0:Rat) ≤ 1 by decide +kernel) pr base (by grind)
  rwa [Rat.one_mul] at y

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Shape.absCap
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Shape.unitCap
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Shape.affineCap
