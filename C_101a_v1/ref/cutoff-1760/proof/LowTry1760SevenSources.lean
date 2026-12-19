/- Derived from SevenSources.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760SevenType
import LowTry1760TierProducts
noncomputable section
open Classical Private617
namespace FixGraph.Front.Inversion
open FixGraph.Front.Replacement
set_option maxHeartbeats 6400000
set_option maxRecDepth 62000

structure SevenRange (z E H HD L d y : Rat) : Prop where
  pd : 0 < d
  py : 0 < y
  eq : d=z-L
  le : 0 ≤ L
  ez : z ≤ E
  he : E ≤ H
  ph : 0 < HD
  loss : HD ≤ H-L

def feeRate (E H EL HD d y : Rat) :=
  Fare.select (1/E) (1/H) (d/(EL*H)) (d/(HD*H)) (1/y) (d/(EL*y)) (d/(HD*y))

def OriginKind.width (z E H y : Rat) : OriginKind → Rat
  | .own => z
  | .alt => E
  | .rest => H
  | .lamp => y

variable {z E H HD L d y a b p q r u : Rat}

private theorem onBase (pr : 0 < r) (a : d*r ≤ u) : d ≤ (1/r)*u := by
  have n : 0 ≤ 1/r := by
    rw [Rat.div_def,Rat.one_mul]
    exact Rat.le_of_lt (Rat.inv_pos.mpr pr)
  have h := Rat.mul_le_mul_of_nonneg_left a n
  have f := congrArg (fun t => d*t) (show 1/r*r=1 from Rat.div_mul_cancel (by grind))
  grind

private theorem onBoth (pd : 0 < d) (pr : 0 < r) (a : r ≤ u) : d ≤ (d/r)*u := by
  have n : 0 ≤ d/r := by
    rw [Rat.div_def]
    exact Rat.le_of_lt (Rat.mul_pos pd (Rat.inv_pos.mpr pr))
  have h := Rat.mul_le_mul_of_nonneg_left a n
  rw [Rat.div_mul_cancel (by grind)] at h
  exact h

private theorem lampPrice (v : SevenRange z E H HD L d y)
    (k : OriginKind) (nk : k≠.lamp)
    (a : d ≤ p)
    (lo : k=.alt → E-L ≤ p) (hi : k=.rest → H-L ≤ p)
    (py : q=y) :
    d ≤ feeRate E H (E-L) HD d y (arcFare k .lamp)*(p*q) := by
  obtain ⟨pd,pos,eq,le,ez,he,ph,loss⟩ := v
  subst q
  cases k
  · exact onBase pos (Rat.mul_le_mul_of_nonneg_right a (Rat.le_of_lt pos))
  · exact onBoth pd (Rat.mul_pos (show 0 < E-L by grind) pos)
      (Rat.mul_le_mul_of_nonneg_right (lo rfl) (Rat.le_of_lt pos))
  · exact onBoth pd (Rat.mul_pos ph pos)
      (Rat.mul_le_mul_of_nonneg_right (Rat.le_trans loss (hi rfl)) (Rat.le_of_lt pos))
  · exact (nk rfl).elim

private theorem lightEdge (v : SevenRange z E H HD L d y)
    (k : OriginKind) (nk : k≠.lamp) (ub : b ≤ L)
    (lp : k.width z E H y - b ≤ p) (py : q=y) :
    d ≤ feeRate E H (E-L) HD d y (arcFare k .lamp)*(p*q) := by
  have l : z ≤ k.width z E H y := by
    have := v.ez
    have := v.he
    cases k <;> dsimp only [OriginKind.width] <;> grind
  have := v.eq
  refine lampPrice v k nk (by grind) ?_ ?_ py
  · intro a; rw [a,OriginKind.width] at lp; grind
  intro a; rw [a,OriginKind.width] at lp; grind

theorem arcSymmetric (k l : OriginKind) : arcFare k l=arcFare l k := by
  cases k <;> cases l <;> rfl

theorem applyPrice (v : SevenRange z E H HD L d y)
    (k l : OriginKind) (ok : arcFare k l ≠ .skip)
    (pa : 0 ≤ a) (pb : 0 ≤ b) (lim : a+b ≤ L)
    (lp : k.width z E H y - a ≤ p) (lq : l.width z E H y - b ≤ q)
    (pp : k=.lamp → p=y) (pq : l=.lamp → q=y) :
    d ≤ feeRate E H (E-L) HD d y (arcFare k l)*(p*q) := by
  by_cases la : l=.lamp
  · subst l
    exact lightEdge v k (fun e => ok (by rw [e];rfl)) (by grind) lp (pq rfl)
  by_cases ka : k=.lamp
  · subst k
    rw [arcSymmetric,Rat.mul_comm p]
    exact lightEdge v l la (by grind) lq (pp rfl)
  obtain ⟨pd,_,eq,le,ez,he,ph,loss⟩ := v
  have ee : 0 < E := by grind
  have hh : 0 < H := by grind
  cases k <;> cases l <;> try exact (ka rfl).elim
  all_goals try exact (la rfl).elim
  all_goals try exact (ok rfl).elim
  all_goals dsimp only [OriginKind.width] at lp lq
  · have t := smallerList ez (by grind) pa pb lim lp lq
    exact onBase ee (by rw [eq]; exact t)
  · have t := smallerList (Rat.le_trans ez he) (by grind) pa pb lim lp lq
    exact onBase hh (by rw [eq]; exact t)
  · have t := smallerList (L:=L) ez (by grind) pb pa (by grind) lq lp
    exact onBase ee (by rw [eq,Rat.mul_comm p q]; exact t)
  · exact onBoth pd (Rat.mul_pos (show 0 < E-L by grind) hh)
      (smallerList he (by grind) pa pb lim lp lq)
  · have t := smallerList (L:=L) (Rat.le_trans ez he) (by grind) pb pa (by grind) lq lp
    exact onBase hh (by rw [eq,Rat.mul_comm p q]; exact t)
  · have t := smallerList (L:=L) he (by grind) pb pa (by grind) lq lp
    exact onBoth pd (Rat.mul_pos (show 0 < E-L by grind) hh) (by rw [Rat.mul_comm p q]; exact t)
  have t := smallerList (show H ≤ H from Rat.le_refl) (by grind) pa pb lim lp lq
  exact onBoth pd (Rat.mul_pos ph hh)
    (Rat.le_trans (Rat.mul_le_mul_of_nonneg_right loss (Rat.le_of_lt hh)) t)

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.applyPrice
