/- Derived from HighBlock.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Adapted imports and estimates for the three-row argument in the 1,760 proof. -/
import LowNewTrade
import LowNewOwners

noncomputable section
open Classical
namespace FixGraph.Front.Route
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000
variable {V : Type} [Space V]
variable {G : Graph V} {P A B Z : V → Prop} {i j : V} {r : Int}

/-- The saving is twice the missing-edge count, so its upper bound is v²/2. -/
theorem halfDebt (m : cap G Z 2) : 2*debt G Z ≤ size Z * size Z := by
  by_cases pos : 2 ≤ size Z
  · let q := size Z / 2
    have t := (turan G Z q 2 (by unfold q;omega) (by decide) m).1
    have b : size Z = 2*q ∨ size Z = 2*q+1 := by unfold q; omega
    unfold bd at t
    unfold debt
    rcases b with h|h <;> rw [h] at t ⊢ <;> grind
  · by_cases zero : size Z = 0
    · have t := debtHigh G Z
      rw [zero] at t ⊢
      omega
    have zn := sz Z
    have s : size Z = 1 := by omega
    have m1 : cap G Z 1 := fun _ sub _ => Int.le_trans (sizeMono sub) (Int.le_of_eq s)
    have t := (turan G Z 1 1 (by decide) (by decide) m1).1
    unfold bd at t
    unfold debt
    rw [s] at t ⊢
    omega

def remaining (G : Graph V) (A B : V → Prop) (r : Int) (x : V) :=
  r-1-size (misses G A x)-size (misses G B x)

/-- Quota with an arbitrary third set. The crossing term is the actual number
    of edges between the two private cliques. -/
theorem grouped (F : Frame G P r) (a : clique G A) (b : clique G B)
    (dis : ∀ x, A x → B x → False) (out : ∀ x, Z x → ¬ A x ∧ ¬ B x) :
    2*onS Z (remaining G A B r) ≤
      2*((r-1)+(r-size A-1)*(r-size B-1)-onS A (deg G B)) + debt G Z := by
  let T := fun x => A x ∨ B x
  have t : ∀ x, I (T x) = I (A x)+I (B x) := unionCut dis
  have q : ∀ x, T x → Z x → False :=
    fun x w z => Or.elim w (out x z).1 (out x z).2
  have lo := debtLow F (fun x => T x ∨ Z x)
  rw [debtCut (unionCut q),cutSize (unionCut q)] at lo
  have eq : onS Z (remaining G A B r) =
       size Z * (r-1) - onS Z (fun x => size (misses G T x)) := by
    rw [← onConst,← onSub]
    apply onEq
    intro x _
    unfold remaining
    rw [missCut t]
    omega
  have vo : onS A (deg G T) = vol G A + onS A (deg G B) := by
    unfold vol; rw [← onAdd];exact onEq fun x _ => degCut G t x
  have de : debt G T = 2*(size A*size B-onS A (deg G B)) := by
    unfold debt
    rw [volCut G t,vo,cliqueVol a,cliqueVol b,cutSize t]
    grind
  rw [de,cutSize t] at lo
  rw [eq]
  grind

theorem highBlock (F : Frame G P r) (m : cap G (allV V) r) (a : P i) (b : P j)
    (ij : i ≠ j) (d : ∀ x, Z x → G.adj x i ∧ G.adj x j) :
    let A := sole G P i
    let B := sole G P j
    2*debt G Z ≤ size Z * size Z ∧
    2*onS Z (remaining G A B r) ≤
      2*((r-1)+(r-size A-1)*(r-size B-1)-onS A (deg G B)) + debt G Z := by
  have cc := pairCap F m a b ij.symm
  have zz : cap G Z 2 := by
    intro U sub sep
    exact cc U (fun x h => (twoNeighbours F a b ij (d x (sub x h)).1 (d x (sub x h)).2).2.2) sep
  refine ⟨halfDebt zz,grouped F (F.rows i a) (F.rows j b) (apartRows a ij) ?_⟩
  intro x z
  exact ⟨fun e => ij (e.2 j b (d x z).2).symm, fun e => ij (e.2 i a (d x z).1)⟩

end FixGraph.Front.Route
set_option pp.fullNames true in
#print axioms FixGraph.Front.Route.highBlock
