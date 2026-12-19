/- Derived from FinishDemand.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760Fallback
import LowTry1760Replacement

/-! The extension needs only avoidance of the prescribed set and
    no conflicts between representatives at different required labels.
    Their row membership is used in obtaining those facts, not here. -/
noncomputable section
open Classical FixGraph.Front.Inversion FixGraph.Front.Replacement
namespace FixGraph.Front.Extension
set_option maxHeartbeats 2000000

variable {V : Type} [Space V]
variable {G : Graph V} {P A : V → Prop} {B : V → V → Prop}
variable {r : Int} {F : V → Rat} {ρ σ : Rat}

def completes (G : Graph V) (R A : V → Prop) : Prop :=
  ∃ f : V → V, (∀ i, R i → ∀ x, A x → ¬G.adj (f i) x) ∧
    ∀ i j, R i → R j → G.adj (f i) (f j) → i=j

theorem noSingle (bound : cap G (allV V) r) (order : size P = r) (x : V) :
    ¬ completes G P (fun y => y=x) := by
  rintro ⟨f,avoid,free⟩
  have sep (u v : V) (hu : u=x) (hv : v=x) (_ : G.adj u v) := hu.trans hv.symm
  have h := addRows (A:=fun y => y=x) (L:=P) bound sep f avoid free
  have z : size (fun y => y=x) = 1 := sing x
  omega

theorem noPair (bound : cap G (allV V) r) (order : size P = r)
    {i x y : V} (pi : P i) (n : ¬G.adj x y) :
    ¬ completes G (fun j => P j ∧ j≠i) (fun z => z=x ∨ z=y) := by
  rintro ⟨f,avoid,free⟩
  have sep (u v : V) (hu : u=x ∨ u=y) (hv : v=x ∨ v=y) (a : G.adj u v) : u=v := by
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
    · rfl
    · exact False.elim (n a)
    · exact False.elim (n (G.sym a))
    · rfl
  have h := addRows (A:=fun z => z=x ∨ z=y) (L:=fun j => P j ∧ j≠i) bound sep f avoid free
  have ne : x ≠ y := by intro e; subst y; exact n (G.refl x)
  have cnt := size2 (P:=fun z => z=x ∨ z=y) (Or.inl rfl) (Or.inr rfl) ne
  have rest := apartOne P i pi
  omega

/-- A successful extension at every demanded singleton gives the
    global pointwise bound required by the pair construction. -/
theorem finishDemand (bound : cap G (allV V) r) (order : size P = r)
    (need : demanded G P B ρ σ F)
    (one : ∀ i, P i → ∀ x, deficient G (B i) ρ F x → σ ≤ missed G (B i) ρ x →
      completes G P (fun z => z=x))
    (two : (∀ i, P i → ¬ onePoint G (B i) ρ σ F) →
      ∀ i, P i → ∀ x y, deficient G (B i) ρ F x → deficient G (B i) ρ F y →
        ¬ G.adj x y → missed G (B i) ρ x < σ → missed G (B i) ρ y < σ →
        F x + F y < σ → completes G (fun j => P j ∧ j≠i) (fun z => z=x ∨ z=y)) :
    False := by
  rcases need with ⟨i,pi,x,h,t⟩ | ⟨s,i,pi,x,y,h,k,n,u,v,b⟩
  · exact noSingle bound order x (one i pi x h t)
  exact noPair bound order pi n (two s i pi x y h k n u v b)

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.finishDemand
