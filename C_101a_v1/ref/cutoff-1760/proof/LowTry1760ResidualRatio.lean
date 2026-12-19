/- Derived from ResidualRatio.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760CapBasics

/-! Endpoint transport for thresholds. The positive part is taken
    after multiplying the load by its own remaining width. -/
noncomputable section
open FixGraph.Front.Replacement
namespace FixGraph.Front.Extension
set_option maxHeartbeats 3400000

variable {L U a b k : Rat} {f g : Rat → Rat}

/-- Endpoint dominance is closed under maxima and nonnegative scaling.
    z may exceed neither, either or both endpoints. -/
def Controlled (L U : Rat) (f : Rat → Rat) : Prop :=
  ∀ x z w c : Rat, L ≤ x → x ≤ U → 0 ≤ w → 0 ≤ c →
    c*f L*max 0 (z-L) ≤ w → c*f U*max 0 (z-U) ≤ w →
    c*f x*max 0 (z-x) ≤ w

theorem Controlled.bound (h : Controlled L U f) {x : Rat} (lo : L ≤ x) (hi : x ≤ U)
    (z : Rat) (low : 0 ≤ f L) :
    f x*max 0 (z-x) ≤ max (f L*max 0 (z-L)) (f U*max 0 (z-U)) := by
  obtain ⟨a,b⟩ := maxBoth (f L*max 0 (z-L)) (f U*max 0 (z-U))
  have p := Rat.le_trans (Rat.mul_nonneg low (maxBoth _ _).1) a
  simpa only [Rat.one_mul] using h x z _ 1 lo hi p (by grind)
    (by rw [Rat.one_mul]; exact a) (by rw [Rat.one_mul]; exact b)

theorem Controlled.scale (h : Controlled L U f) (p : 0 ≤ k) :
    Controlled L U (fun x => k*f x) := by
  intro x z w c lo hi pw pc l r
  have v := h x z w (c*k) lo hi pw (Rat.mul_nonneg pc p)
    (by grind) (by grind)
  grind

theorem Controlled.maximum (hf : Controlled L U f) (hg : Controlled L U g) :
    Controlled L U (fun x => max (f x) (g x)) := by
  intro x z w c lo hi pw pc l r
  have mx (t : Rat) (endp : c*max (f t) (g t)*max 0 (z-t) ≤ w) :
      c*f t*max 0 (z-t) ≤ w ∧ c*g t*max 0 (z-t) ≤ w := by
    have nn := (maxBoth 0 (z-t)).1
    have m := maxBoth (f t) (g t)
    exact ⟨Rat.le_trans (Rat.mul_le_mul_of_nonneg_right
      (Rat.mul_le_mul_of_nonneg_left m.1 pc) nn) endp,
      Rat.le_trans (Rat.mul_le_mul_of_nonneg_right
      (Rat.mul_le_mul_of_nonneg_left m.2 pc) nn) endp⟩
  obtain ⟨f1,g1⟩ := mx L l
  obtain ⟨f2,g2⟩ := mx U r
  change c*(if f x ≤ g x then g x else f x)*max 0 (z-x) ≤ w
  split
  · exact hg x z w c lo hi pw pc g1 g2
  exact hf x z w c lo hi pw pc f1 f2

theorem Controlled.same (hf : Controlled L U f) (eq : ∀ x, L ≤ x → x ≤ U → f x=g x) :
    Controlled L U g := by
  intro x z w c lo hi pw pc left right
  have gap := Rat.le_trans lo hi
  rw [←eq x lo hi]
  rw [←eq L Rat.le_refl gap] at left
  rw [←eq U gap Rat.le_refl] at right
  exact hf x z w c lo hi pw pc left right

theorem ratioControl (k : Rat) (pos : ∀ x, L ≤ x → x ≤ U → 0 < a-b*x) :
    Controlled L U (fun x => k/(a-b*x)) := by
  intro x z w c lo hi pw pc left right
  have gap := Rat.le_trans lo hi
  have raw (t : Rat) (pl : L ≤ t) (pu : t ≤ U) (d : Rat) :
      c*(k/(a-b*t))*d ≤ w ↔ c*k*d ≤ w*(a-b*t) := by
    have h := pos t pl pu
    have eq : k/(a-b*t)*(a-b*t)=k := Rat.div_mul_cancel (by grind)
    have prod := congrArg (fun n => c*n*d) eq
    constructor
    · intro e
      have u := Rat.mul_le_mul_of_nonneg_right e (Rat.le_of_lt h)
      grind
    intro e
    apply Rat.le_of_mul_le_mul_right _ h
    grind
  rw [raw L Rat.le_refl gap] at left
  rw [raw U gap Rat.le_refl] at right
  rw [raw x lo hi]
  have p := Rat.mul_nonneg pw (Rat.le_of_lt (pos x lo hi))
  by_cases nn : 0 ≤ c*k
  · have linL := Rat.mul_le_mul_of_nonneg_left (maxBoth 0 (z-L)).2 nn
    have linU := Rat.mul_le_mul_of_nonneg_left (maxBoth 0 (z-U)).2 nn
    change c*k*(if 0 ≤ z-x then z-x else 0) ≤ w*(a-b*x)
    split
    · by_cases dir : 0 ≤ w*b-c*k
      · have u := Rat.mul_nonneg dir (show 0 ≤ U-x by grind)
        grind
      have u := Rat.mul_nonneg (show 0 ≤ c*k-w*b by grind) (show 0 ≤ x-L by grind)
      grind
    grind
  have u := Rat.mul_nonneg (show 0 ≤ -(c*k) by grind) (maxBoth 0 (z-x)).1
  grind

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.ratioControl
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Controlled.maximum
