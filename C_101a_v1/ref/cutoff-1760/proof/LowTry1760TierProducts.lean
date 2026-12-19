/- Derived from TierProducts.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760SpecialPrice
noncomputable section
open Classical Private617
namespace FixGraph.Front.Inversion
open FixGraph.Front.Replacement
set_option maxHeartbeats 4100000

variable {B C D L w x y a b s t : Rat}

/-- Pair loss can be charged against the smaller pre-service floor.
An exceptional unthinned row may itself have B less than the scale w. -/
theorem smallerList (c : B ≤ C) (l : L ≤ B) (p : 0 ≤ a) (q : 0 ≤ b)
    (s : a+b ≤ L) (u : B-a ≤ x) (v : C-b ≤ y) :
    (B-L)*C ≤ x*y := by
  have h₁ := Rat.mul_nonneg (show 0 ≤ C-B by grind) q
  have h₂ := Rat.mul_nonneg (show 0 ≤ C by grind) (show 0 ≤ L-a-b by grind)
  have h₃ := Rat.mul_nonneg p q
  have h₄ := Rat.mul_le_mul_of_nonneg_right u (show 0 ≤ C-b by grind)
  have h₅ := Rat.mul_le_mul_of_nonneg_left v (show 0 ≤ x by grind)
  grind

/-- The same weighted price works if the larger list is unthinned or
thinned, and also if the exceptional list is absent. -/
theorem smallerTier (c : B ≤ C) (l : L ≤ B) (p : 0 ≤ a) (q : 0 ≤ b)
    (u : a+b ≤ L) (h : B-a ≤ x) (k : C-b ≤ y) (pd : 0 ≤ D)
    (ps : 0 ≤ s) (pt : 0 ≤ t) (low : D ≤ s*(B-L)) (up : w ≤ t*C) :
    w*D ≤ s*t*(x*y) := by
  have b₁ := Rat.mul_le_mul_of_nonneg_left (smallerList c l p q u h k)
    (Rat.mul_nonneg ps pt)
  have b₂ := Rat.mul_le_mul_of_nonneg_right up pd
  have b₃ := Rat.mul_le_mul_of_nonneg_left low
    (Rat.mul_nonneg pt (show 0 ≤ C by grind))
  grind

/-- Scaled coefficient for a single exceptional-vs-ordinary conflict. -/
theorem oneOrigin (s : 0 ≤ t) (k : D ≤ t*(B-L))
    (l : a ≤ L) (a' : B-a ≤ x) (p : 0 < x) : D*(1/x) ≤ t := by
  apply canR p
  have u := Rat.mul_le_mul_of_nonneg_left (show B-L ≤ x by grind) s
  have h := congrArg (fun z => D*z) (show 1/x*x=1 from Rat.div_mul_cancel (by grind))
  grind

theorem twoOrigins (k : w*D ≤ s*t*(x*y)) (p : 0 < x) (q : 0 < y) :
    w*(D*(1/(x*y))) ≤ s*t := by
  have py := Rat.mul_pos p q
  apply canR py
  have h := congrArg (fun z => w*D*z) (show 1/(x*y)*(x*y)=1 from Rat.div_mul_cancel (by grind))
  grind

/-- A regular tier pays exactly w before service and at least D
after every allowed service loss. -/
structure Tier (w D L B s : Rat) : Prop where
  pn : 0 < s
  thin : s ≤ 1
  unit : s*B=w
  safe : L < B
  guard : D ≤ s*(B-L)

theorem tier (ps : 0 < s) (hs : s ≤ 1) (pd : 0 < D)
    (g : D ≤ s*(B-L)) : Tier (s*B) D L B s := by
  refine ⟨ps,hs,rfl,?_,g⟩
  apply Classical.byContradiction
  intro no
  have := Rat.mul_le_mul_of_nonneg_left (show B-L ≤ 0 by grind) (Rat.le_of_lt ps)
  grind

/-- The second guard in the heavy singleton test, with C the floor
away from the unique exceptional loss and X the relaxed service cap. -/
theorem secondTier {X : Rat} (h : Tier w D L B s)
    (l : 0 ≤ L) (u : L ≤ X) (bc : B ≤ C) (r : w*(C-X) ≥ D*C) :
    Tier w D L C (s*(B/C)) ∧ D ≤ (s*(B/C))*(C-X) := by
  obtain ⟨ps,hs,eq,pc,g⟩ := h
  have pe : 0 < B := by grind
  have ph : 0 < C := by grind
  have pm : 0 < B/C := by
    rw [Rat.div_def]
    exact Rat.mul_pos pe (Rat.inv_pos.mpr ph)
  have rm := Rat.mul_pos ps pm
  have m : (s*(B/C))*C=w := by
    rw [Rat.mul_assoc,Rat.div_mul_cancel (by grind)]
    exact eq
  have hi : s*(B/C) ≤ 1 := by
    apply canR ph
    have a := Rat.mul_le_mul_of_nonneg_right hs (Rat.le_of_lt pe)
    grind
  have guard : D ≤ (s*(B/C))*(C-X) := by
    apply canR ph
    have := congrArg (fun z => z*(C-X)) m
    grind
  have k := Rat.mul_le_mul_of_nonneg_left (show C-X ≤ C-L by grind) (Rat.le_of_lt rm)
  exact ⟨⟨rm,hi,m,by grind,by grind⟩,guard⟩

theorem Tier.pair (h : Tier w D L B s) (k : Tier w D L C t)
    (pd : 0 ≤ D) (p : 0 ≤ a) (q : 0 ≤ b) (u : a+b ≤ L)
    (hx : B-a ≤ x) (hy : C-b ≤ y) : w*(D*(1/(x*y))) ≤ s*t := by
  obtain ⟨s₀,_,m,s₁,v⟩ := h
  obtain ⟨t₀,_,n,t₁,z⟩ := k
  refine twoOrigins ?_ (by grind) (by grind)
  by_cases c : B ≤ C
  · exact smallerTier c (by grind) p q u hx hy pd (Rat.le_of_lt s₀)
      (Rat.le_of_lt t₀) v (by grind)
  · have g := smallerTier (show C ≤ B by grind) (by grind) q p
      (show b+a ≤ L by grind) hy hx pd (Rat.le_of_lt t₀)
      (Rat.le_of_lt s₀) z (w:=w) (by grind)
    grind

theorem Tier.own (k : Tier w D L C t) (pd : 0 < D) (hb : D=B-L)
    (bc : B ≤ C) (p : 0 ≤ a) (q : 0 ≤ b) (u : a+b ≤ L)
    (hx : B-a ≤ x) (hy : C-b ≤ y) : w*(D*(1/(x*y))) ≤ t := by
  obtain ⟨t₀,_,n,t₁,_⟩ := k
  have g := smallerTier bc (L:=L) (by grind) p q u hx hy (Rat.le_of_lt pd)
    (s:=1) (by grind) (Rat.le_of_lt t₀) (by grind) (w:=w) (by grind)
  have z := twoOrigins g (by grind) (by grind)
  grind

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.secondTier
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.Tier.pair
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.Tier.own
