/- Derived from RemnantTerm.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760RemnantLines

/-! For an active point z the supporting line has slope
    1-r+d with r=n/(2(z+c)), d=(z-a)r/(z+c).
    Above a the difference times y+c is (r-d)(y-z)^2. -/
noncomputable section
open Classical Private617 FixGraph.Front.Replacement
namespace FixGraph.Front.Extension
set_option maxHeartbeats 4800000
set_option maxRecDepth 64000

variable {n a c y z r d b M : Rat}

def ordinaryTerm (a c n z : Rat) :=
  max 0 (max 0 (z-a)*(1-n/(2*(z+c))))

private theorem tangentCore (yp : 0 < y+c) (up : d ≤ r)
    (eq : d*(z+c)=(z-a)*r) (same : b*(y+c)=r*(z+c)) :
    (z-a)*(1-r)+(1-r+d)*(y-z) ≤ (y-a)*(1-b) := by
  have h := congrArg (fun w => w*(y-a)) same
  have k := congrArg (fun w => w*(y-z)) eq
  have sq : 0 ≤ (y-z)*(y-z) := by
    by_cases t : z ≤ y
    · exact Rat.mul_nonneg (by grind) (by grind)
    have pos := Rat.mul_nonneg (show 0 ≤ z-y by grind) (show 0 ≤ z-y by grind)
    grind
  have t := Rat.mul_nonneg (show 0 ≤ r-d by grind) sq
  apply canR yp
  grind

theorem ordinaryLines (pa : 0 < a) (pc : 0 ≤ c) (pn : 0 ≤ n) :
    UpLines (ordinaryTerm a c n) := by
  intro z _
  let r := n/(2*(z+c))
  by_cases off : max 0 (z-a)*(1-r) ≤ 0
  · have eq : ordinaryTerm a c n z=0 := by
      change (if 0 ≤ max 0 (z-a)*(1-r) then max 0 (z-a)*(1-r) else 0)=_
      split <;> grind
    refine ⟨0,Rat.le_refl,?_⟩
    intro y _
    rw [eq,Rat.zero_mul,Rat.zero_add]
    exact (maxBoth _ _).1
  have az : a < z := by
    apply Classical.byContradiction
    intro no
    have eq : max 0 (z-a)=0 := by
      rw [Rat.max_def]
      split <;> grind
    rw [eq,Rat.zero_mul] at off
    grind
  have za : max 0 (z-a)=z-a := by rw [Rat.max_def,if_pos (by grind)]
  have pos : 0 < z+c := by grind
  have rp : r*(2*(z+c))=n := Rat.div_mul_cancel (by grind)
  have pr : 0 ≤ r := canR (show 0 < 2*(z+c) by grind) (by grind)
  have low : 0 ≤ 1-r := by
    apply Classical.byContradiction
    intro no
    have t := Rat.mul_nonneg (maxBoth 0 (z-a)).1 (show 0 ≤ r-1 by grind)
    grind
  let d := (z-a)*r/(z+c)
  have eq : d*(z+c)=(z-a)*r := Rat.div_mul_cancel (by grind)
  have nd : 0 ≤ d := by
    have u := Rat.mul_nonneg (show 0 ≤ z-a by grind) pr
    exact canR pos (by grind)
  have up : d ≤ r := by
    have u := Rat.mul_nonneg (show 0 ≤ a+c by grind) pr
    exact canR pos (by grind)
  have act : ordinaryTerm a c n z=(z-a)*(1-r) := by
    change max 0 (max 0 (z-a)*(1-r))=_
    rw [Rat.max_def,if_pos (by grind),za]
  refine ⟨1-r+d,by grind,?_⟩
  intro y _
  rw [act]
  by_cases ay : a < y
  · have posY : 0 < y+c := by grind
    have yr : n/(2*(y+c))*(2*(y+c))=n := Rat.div_mul_cancel (by grind)
    have active : max 0 (y-a)=y-a := by rw [Rat.max_def,if_pos (by grind)]
    have sub : (y-a)*(1-n/(2*(y+c))) ≤ ordinaryTerm a c n y := by
      unfold ordinaryTerm
      rw [active]
      exact (maxBoth _ _).2
    exact Rat.le_trans (tangentCore posY up eq (by grind)) sub
  have u := Rat.mul_nonneg (show 0 ≤ a-y by grind) low
  have t := Rat.mul_nonneg (show 0 ≤ z-y by grind) nd
  exact Rat.le_trans (by grind) (show 0 ≤ ordinaryTerm a c n y from (maxBoth _ _).1)

theorem scaledLines (pa : 0 < a) (pc : 0 ≤ c) (pn : 0 ≤ n) (pm : 0 ≤ M) :
    UpLines (fun z => max 0 (M*max 0 (z-a)*(1-n/(2*(z+c))))) := by
  apply ((ordinaryLines pa pc pn).scale pm).same
  intro z
  let h := max 0 (z-a)*(1-n/(2*(z+c)))
  rw [Rat.mul_assoc M]
  change M*max 0 h=max 0 (M*h)
  rw [Rat.max_def,Rat.max_def]
  by_cases ok : 0 ≤ h
  · rw [if_pos ok,if_pos (Rat.mul_nonneg pm ok)]
  have u := Rat.mul_nonneg pm (show 0 ≤ -h by grind)
  rw [if_neg ok]
  split <;> grind

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.scaledLines
