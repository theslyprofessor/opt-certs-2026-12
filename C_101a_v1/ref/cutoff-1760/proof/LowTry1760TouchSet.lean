/- Derived from TouchSet.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760AffineVolume
import LowNewOwners
import LowTry1760Excess
import LowTry1760PartVolume
noncomputable section
open Classical
namespace FixGraph.Front.Inversion
open FixGraph.Front.Replacement
set_option maxHeartbeats 5200000
set_option maxRecDepth 60000

variable {V J : Type} [Space V] [Space J]
variable {G : Graph V} {A D W : V → Prop} {P : J → Prop} {B : J → V → Prop}
variable {k r : Int}

theorem putClique (cl : clique G A) (dis : ∀ x, A x → W x → False) :
    vol G (fun x => A x ∨ W x) =
      size A*size A + 2*onS A (deg G W) + vol G W := by
  have c := unionCut dis
  have z : onS A (deg G (fun x => A x ∨ W x)) = vol G A + onS A (deg G W) := by
    unfold vol
    rw [←onAdd]
    exact onEq (fun x _ => degCut G c x)
  rw [volCut G c,z,cliqueVol cl]
  grind

/-- The slope 2 tangent retains the sign of the size deviation of W.
No clique or size assumption on W. -/
theorem touchSet (g : Tangents G r) (hr : 2 ≤ r)
    (cl : clique G A) (dis : ∀ x, A x → W x → False) :
    2*onS A (deg G W) ≤ debt G W + 2*r + 2*(size A-r)*(size W-r) := by
  have h := g (fun x => A x ∨ W x) 2 (by omega) hr
  rw [putClique cl dis,cutSize (unionCut dis)] at h
  unfold debt
  grind

theorem touchSplit (g : Tangents G r) (hr : 2 ≤ r)
    (cl : clique G A) (dis : ∀ x, A x → W x → False)
    (s : IsSplit W P B) :
    2*onS A (deg G W) ≤ debtIn G P B + 2*r*size P +
      2*(size A-r)*(size W-size P*r) := by
  have h (i : J) (pi : P i) :
      2*onS (B i) (deg G A) ≤ debt G (B i) + 2*r + 2*(size A-r)*(size (B i)-r) := by
    rw [cross]
    exact touchSet g hr cl (fun x a b => dis x a (s.inside pi b))
  have z := onMono h
  rw [onMul,←s (deg G A),cross,onAdd,onAdd,onConst,onMul,onSub,s.total,onConst] at z
  unfold debtIn
  grind

theorem touchWhole (g : Tangents G r) (hk : 1 ≤ k) (hr : k+1 ≤ r)
    (cl : clique G A) (dis : ∀ x, A x → W x → False) :
    2*onS A (deg G W) ≤ beta G W r k + (size W-k*r)*(size W-k*r)
      - 2*(r-size A)*(size W-k*r) + r*k*(k+1) := by
  have h := g (fun x => A x ∨ W x) (k+1) (by omega) hr
  rw [putClique cl dis,cutSize (unionCut dis)] at h
  unfold beta
  grind

/-- Joint charge includes all edges between the special cliques. -/
theorem touchTwo (g : Tangents G r) (hk : 0 ≤ k) (hr : k+2 ≤ r)
    (cl : clique G A) (dis : ∀ x, A x → W x → False)
    (cl' : clique G D) (dis' : ∀ x, D x → W x → False)
    (ad : ∀ x, A x → D x → False) :
    2*(onS A (deg G W)+onS D (deg G W)+onS A (deg G D)) ≤
      beta G W r k + (size W-k*r)*(size W-k*r)
      - 2*((r-size A)+(r-size D))*(size W-k*r)
      + 2*(r-size A)*(r-size D) + r*(k+1)*(k+2) := by
  have c : ∀ x, D x → (A x ∨ W x) → False :=
    fun x d p => p.elim (fun a => ad x a d) (dis' x d)
  have h := touchWhole g (k:=k+1) (by omega) (by omega) cl' c
  have e : onS D (deg G (fun x => A x ∨ W x)) =
      onS A (deg G D) + onS D (deg G W) := by
    rw [cross G A D,←onAdd]
    exact onEq fun x _ => degCut G (unionCut dis) x
  unfold beta at *
  rw [putClique cl dis,cutSize (unionCut dis),e] at h
  grind

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.touchSplit
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.touchTwo
