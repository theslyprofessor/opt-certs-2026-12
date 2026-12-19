/- Derived from RemnantLines.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760CapBasics

/-! A nonnegative supporting slope on the nonnegative half-line
    suffices for both monotonicity and convexity. -/
noncomputable section
open Classical Private617 FixGraph.Front.Replacement
namespace FixGraph.Front.Extension
set_option maxHeartbeats 4400000

def UpLines (f : Rat → Rat) : Prop :=
  ∀ z, 0 ≤ z → ∃ t, 0 ≤ t ∧ ∀ y, 0 ≤ y → f z+t*(y-z) ≤ f y

variable {x y k c : Rat} {f g : Rat → Rat}

theorem UpLines.linear (pc : 0 ≤ c) : UpLines (fun z => c*z) := by
  intro z _
  refine ⟨c,pc,?_⟩
  intro y _
  grind

theorem UpLines.zero : UpLines (fun _ => 0) := by
  intro z _
  exact ⟨0,Rat.le_refl,by intro y _; grind⟩

theorem UpLines.scale (p : UpLines f) (pc : 0 ≤ c) : UpLines (fun z => c*f z) := by
  intro z nz
  obtain ⟨t,nn,low⟩ := p z nz
  refine ⟨c*t,Rat.mul_nonneg pc nn,?_⟩
  intro y ny
  have h := Rat.mul_le_mul_of_nonneg_left (low y ny) pc
  grind

theorem UpLines.add (p : UpLines f) (q : UpLines g) : UpLines (fun z => f z+g z) := by
  intro z nz
  obtain ⟨s,a,u⟩ := p z nz
  obtain ⟨t,b,v⟩ := q z nz
  refine ⟨s+t,by grind,?_⟩
  intro y ny
  have c := u y ny
  have d := v y ny
  grind

theorem UpLines.join (p : UpLines f) (q : UpLines g) :
    UpLines (fun z => max (f z) (g z)) := by
  intro z nz
  by_cases h : f z ≤ g z
  · obtain ⟨t,b,v⟩ := q z nz
    refine ⟨t,b,?_⟩
    intro y ny
    have eq : max (f z) (g z) = g z := by rw [Rat.max_def,if_pos h]
    change max (f z) (g z)+t*(y-z) ≤ max (f y) (g y)
    rw [eq]
    exact Rat.le_trans (v y ny) (maxBoth _ _).2
  obtain ⟨t,b,v⟩ := p z nz
  refine ⟨t,b,?_⟩
  intro y ny
  have eq : max (f z) (g z) = f z := by rw [Rat.max_def,if_neg h]
  change max (f z) (g z)+t*(y-z) ≤ max (f y) (g y)
  rw [eq]
  exact Rat.le_trans (v y ny) (maxBoth _ _).1

theorem UpLines.same (p : UpLines f) (eq : ∀ z, f z = g z) : UpLines g := by
  rw [←show f=g from funext eq]
  exact p

theorem UpLines.mono (p : UpLines f) (px : 0 ≤ x) (le : x ≤ y) : f x ≤ f y := by
  obtain ⟨t,nn,h⟩ := p x px
  have u := h y (by grind)
  have s := Rat.mul_nonneg nn (show 0 ≤ y-x by grind)
  grind

theorem UpLines.convex (p : UpLines f) (px : 0 ≤ x) (py : 0 ≤ y)
    (lo : 0 ≤ k) (hi : k ≤ 1) : f (mix k x y) ≤ mix k (f x) (f y) := by
  have nz : 0 ≤ mix k x y := by
    have h := blendLe lo hi px py
    unfold mix at *
    grind
  obtain ⟨t,_,h⟩ := p _ nz
  have r := blendLe lo hi (h x px) (h y py)
  unfold mix at r ⊢
  grind

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.UpLines.convex
