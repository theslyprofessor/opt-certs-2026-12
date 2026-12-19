/- Derived from Owners.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Adapted imports and estimates for the three-row argument in the 1,760 proof. -/
import LowNewMass
noncomputable section
open Classical
namespace FixGraph.Front
set_option maxHeartbeats 3200000
variable {V : Type} [Space V]
variable {G : Graph V} {P A B W : V → Prop} {r : Int} {i : V}

omit [Space V] in
theorem unionCut (dis : ∀ x, A x → B x → False) (x : V) :
    I (A x ∨ B x) = I (A x) + I (B x) := by
  by_cases a : A x
  · simp [I,a,show ¬ B x from dis x a]
  · simp [I,a]

theorem joinQuota (h : Frame G P r) (q : clique G A) (dis : ∀ x, A x → B x → False)
    {d t : Int} (hd : 0≤d) (u : ∀ x, B x → d*size (misses G A x) ≤ t)
    (k : Int) (lo : 0 ≤ k) (hi : k ≤ size B) :
    d*(2*(r-1)*(size A+k-r)) ≤ 2*t*k+d*k*k := by
  obtain ⟨T,subT,s⟩ := trimSet lo hi
  have c : ∀ v, I (A v ∨ T v) = I (A v) + I (T v) :=
    unionCut fun x p a => dis x p (subT x a)
  have l := Int.mul_le_mul_of_nonneg_left (debtLow h (fun v => A v ∨ T v)) hd
  have w := debtUpper (G:=G) (t:=t) c hd (fun x a => u x (subT x a))
  have z : debt G A = 0 := by rw [debt,cliqueVol q,Int.sub_self]
  rw [cutSize c] at l
  rw [z,Int.mul_zero,Int.zero_add] at w
  rw [←s]
  exact Int.le_trans l w

private theorem closeSmall {a k : Int} (hr : 999≤r) (p : 10*(r-a) ≤ r)
    (kl : r ≤ 8*k) (ku : 8*k ≤ r+8)
    (v : 9*(2*(r-1)*(a+k-r)) ≤ 2*r*k+9*k*k) : False := by
  have f := Int.mul_nonneg (show 0 ≤ r-1 by omega) (show 0 ≤ 10*a-9*r by omega)
  have l := Int.mul_nonneg (show 0 ≤ 8*k-r by omega) (show 0 ≤ r by omega)
  have u := Int.mul_nonneg (show 0 ≤ r+8-8*k by omega) (show 0 ≤ k by omega)
  have b := Int.mul_nonneg (show 0 ≤ r by omega) (show 0 ≤ r-999 by omega)
  grind

private theorem closeHot {a k : Int} (hr : 999≤r) (p : 10*(r-a) ≤ r)
    (kl : r ≤ 3*k) (ku : 3*k ≤ r+3)
    (v : 25*(2*(r-1)*(a+k-r)) ≤ 2*(13*r)*k+25*k*k) : False := by
  have f := Int.mul_nonneg (show 0 ≤ r-1 by omega) (show 0 ≤ 10*a-9*r by omega)
  have l := Int.mul_nonneg (show 0 ≤ 3*k-r by omega) (show 0 ≤ r by omega)
  have u := Int.mul_nonneg (show 0 ≤ r+3-3*k by omega) (show 0 ≤ k by omega)
  have b := Int.mul_nonneg (show 0 ≤ r by omega) (show 0 ≤ r-999 by omega)
  grind

def cell (f : V → V) (i x : V) := f x=i
def extra (G : Graph V) (P : V → Prop) (f : V → V) (i x : V) :=
  cell f i x ∧ ¬sole G P i x
def inbound (G : Graph V) (P : V → Prop) (r : Int) (f : V → V) (i x : V) :=
  f x ≠ i ∧ Hot G P r x i
def active (G : Graph V) (P : V → Prop) (r : Int) (f : V → V) (i x : V) :=
  cell f i x ∧ ¬Cold G P r i x

variable {f : V → V}

theorem member (_a : P i) (w : ∀ v, Owner G P r v (f v)) (x : V) (y : sole G P i x) :
    cell f i x := y.2 _ (w x).1 (w x).2.1

theorem cellCut (a : P i) (w : ∀ v, Owner G P r v (f v)) (x : V) :
    I (cell f i x) = I (sole G P i x) + I (extra G P f i x) := by
  by_cases p : sole G P i x
  · simp [I,extra,p,member a w x p]
  · simp [I,extra,p]

theorem occupancy (h : Frame G P r) (hr : 999≤r) (b : Small G P r) (a : P i)
    (w : ∀ v, Owner G P r v (f v)) :
    8*size (extra G P f i) ≤ r ∧
    3*(size (extra G P f i)+size (inbound G P r f i)) ≤ r := by
  let O := extra G P f i
  let H := inbound G P r f i
  let J := fun x => O x ∨ H x
  have u : ∀ x, O x → 9*size (misses G (sole G P i) x) ≤ r := by
    intro x p
    rw [←show f x=i from p.1];exact (w x).2.2
  have v : ∀ x, J x → 25*size (misses G (sole G P i) x) ≤ 13*r := by
    rintro x (p|p)
    · have := u x p;omega
    · exact p.2
  have d : ∀ x, sole G P i x → J x → False := by
    rintro x y (p|p)
    · exact p.2 y
    · exact p.1 (member a w x y)
  have t : size J = size O+size H :=
    cutSize (unionCut (A:=O) (B:=H) fun x p y => y.1 p.1)
  constructor
  · apply Classical.byContradiction;intro n
    have z := joinQuota (B:=O) h (h.rows i a) (fun _ p y => y.2 p) (by decide) u
      (r/8+1) (by omega) (by unfold O;omega)
    exact closeSmall hr (b i a) (by omega) (by omega) z
  · apply Classical.byContradiction;intro n
    change ¬3*(size O+size H) ≤ r at n
    have z := joinQuota h (h.rows i a) d (by decide) v (r/3+1) (by omega) (by omega)
    exact closeHot hr (b i a) (by omega) (by omega) z
end FixGraph.Front
