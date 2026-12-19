/- Derived from CopyPlain.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760CopyJoint
import LowTry1760CopySlopes

noncomputable section
open Classical
namespace FixGraph.Front.Inversion
open FixGraph.Front.Replacement (pull Tangents slopeCopies)
set_option maxHeartbeats 4200000
set_option maxRecDepth 60000

variable {V U : Type} [Space V] [Space U]

theorem deltaMono {F H : Graph V} {X W : V → Prop}
    (monoF : ∀ x y, H.adj x y → F.adj x y)
    (inc : ∀ x, X x → W x) :
    vol F X-vol H X ≤ vol F W-vol H W := by
  unfold vol
  rw [←onSub,←onSub]
  apply mono
  intro x
  by_cases hx : X x
  · rw [pos hx,pos (inc _ hx),Int.one_mul,Int.one_mul]
    exact localDiff inc (fun i j _ _ => monoF i j) x hx
  rw [neg hx,Int.zero_mul]
  have n : deg H W x ≤ deg F W x := by
    rw [degSize,degSize]
    exact sizeMono fun y p => ⟨p.1,monoF x y p.2⟩
  exact Int.mul_nonneg (nn _) (Int.sub_nonneg.mpr n)

variable {G : Graph V} {F : Graph (V × U)} {r : Int}
variable {A S W : V × U → Prop}

/-- The no-light part of T1. The full added-volume term on the right
may subsequently be minimized against the light estimate. -/
theorem copyPlain (b : Best F W A)
    (tangent : Tangents G r) (n : 0 < num U)
    (monoF : ∀ x y : V × U, G.adj x.1 y.1 → F.adj x y)
    (sub : ∀ i, S i → A i) (nonempty : 0 < size S) (enough : size S ≤ r) :
    let X := homes F W A S
    let q := size S
    let d := q*(r*num U)-size X
    let D := vol F W - vol (pull G Prod.fst) W
    q*clashes F S (home F W A) ≤
      (q-1)*d*d + q*(D+num U*num U*r*q*(q-1)) := by
  intro X q d D
  let B := pull G (@Prod.fst V U)
  have within (x : V × U) (p : X x) : W x := by
    obtain ⟨i,_,h⟩ := p
    exact h.1
  have added : vol F X - vol B X ≤ D := deltaMono (H:=B) monoF within
  have rough : 2*(q-1)*r*num U*size X - q*(q-1)*(r*r+r)*num U*num U ≤ debt B X :=
    slopeCopies tangent (sz _) enough n X
  have base : -beta F X (r*num U) q ≤ d*d + D + num U*num U*r*q*(q-1) := by
    unfold beta d
    unfold debt at rough
    grind
  have z := Int.mul_le_mul_of_nonneg_left base (show 0≤q from sz _)
  have s : IsSplit X S (home F W A) := homeSplit F W sub
  have cl (i : V × U) (p : S i) : clique F (home F W A i) := cliqueHome b i (sub i p)
  have h : q*clashes F S (home F W A) ≤ -q*beta F X (r*num U) q - d*d :=
    privateVolume s nonempty cl (r*num U)
  grind

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.copyPlain
