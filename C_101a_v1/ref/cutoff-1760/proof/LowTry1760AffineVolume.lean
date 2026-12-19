/- Derived from AffineVolume.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760HeavyResidual

noncomputable section
open Classical
namespace FixGraph.Front.Replacement
set_option maxHeartbeats 3600000
set_option maxRecDepth 60000
variable {V C : Type} [Space V] [Space C]
variable {F : C → Graph V} {G : Graph V} {r : Int}

def Tangents (G : Graph V) (r : Int) : Prop :=
  ∀ (X : V → Prop) (l : Int), 2 ≤ l → l ≤ r →
    vol G X ≤ (size X-l*r)*(size X-l*r) + 2*r*size X - l*r*r + r*l*(l-1)

/-- The same count as Front.quota with any positive integer slope. -/
theorem slope (p : Paint (complete V) F) (hr : 2 ≤ r)
    (colors : num C = r) (caps : ∀ i, cap (F i) (allV V) r) (j : C)
    (X : V → Prop) (a : Int) (ha : 1 ≤ a) :
    (r-1)*(2*a*size X-a*(a+1)*r) ≤ size X*size X - vol (F j) X := by
  have t (x : V) (w : X x) : sum (fun i => deg (F i) X x) = r+size X-1 := by
    have u : (complete V).e x = fun y => y≠x := by
      funext y
      exact propext ⟨Ne.symm,Ne.symm⟩
    rw [degreeSum p,colors,pos w,Int.mul_one,u,onI]
    have := apartOne X x w
    omega
  have all : onS (allV C) (fun i => vol (F i) X) = size X*(r+size X-1) := by
    have z : onS (allV C) (fun i => vol (F i) X) = sum (fun i => vol (F i) X) := by
      unfold onS
      apply eq
      intro i
      rw [pos (show allV C i from trivial),Int.one_mul]
    rw [z]
    unfold vol
    rw [←onSum,onEq t,onConst]
  let U := fun i => allV C i ∧ i≠j
  have u : size U + 1 = r := (apartOne (allV C) j trivial).trans ((allSize C).trans colors)
  have z : onS U (fun _ => bd a r (size X)) ≤ onS U (fun i => vol (F i) X) :=
    onMono fun i _ => (turan _ _ a r ha (by omega) (restrictCap (caps i) X)).1
  rw [cut (A:=U) (B:=fun i => i=j) (dropPoint (allV C) j trivial),onOne] at all
  rw [onConst,show size U = r-1 by omega] at z
  unfold bd at z
  grind

private theorem interpolate {l m v : Int} (hl : 2 ≤ l) (hu : l ≤ r)
    (a : (r-1)*(2*(l-1)*m-(l-1)*(l-1+1)*r) ≤ m*m-v)
    (b : (r-1)*(2*l*m-l*(l+1)*r) ≤ m*m-v) :
    v ≤ (m-l*r)*(m-l*r) + 2*r*m - l*r*r + r*l*(l-1) := by
  have L := Int.mul_le_mul_of_nonneg_left a (show 0 ≤ r-l by omega)
  have H := Int.mul_le_mul_of_nonneg_left b (show 0 ≤ l-1 by omega)
  apply Classical.byContradiction
  intro bad
  have s := Int.mul_pos (show 0 < r-1 by omega)
    (show 0 < v - ((m-l*r)*(m-l*r) + 2*r*m - l*r*r + r*l*(l-1)) by omega)
  grind

theorem layerTangents (c : V → V → C) (sym : ∀ x y, c x y = c y x) (j : C)
    (colors : num C = r) (caps : ∀ i, cap (layer c sym i) (allV V) r) :
    Tangents (layer c sym j) r := by
  have p : Paint (complete V) (layer c sym) := by
    constructor
    · intro x y h
      exact ⟨fun _ => h,fun _ => ⟨c x y,Or.inr rfl⟩⟩
    · intro i k x y h l m
      exact (l.resolve_left h).symm.trans (m.resolve_left h)
  intro X l hl hu
  exact interpolate hl hu (slope p (by omega) colors caps j X _ (by omega))
    (slope p (by omega) colors caps j X _ (by omega))

end FixGraph.Front.Replacement
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.layerTangents
