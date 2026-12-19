/- Derived from Collected.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760Issue

/-! Zero off the arrivals, so later restrictions can use ordinary rows.
    The same function F is used for every singleton and pair. -/
noncomputable section
open Classical FixGraph.Front.Inversion FixGraph.Front.Replacement
namespace FixGraph.Front.Extension
set_option maxHeartbeats 3500000

variable {V J : Type} [Space V] [Space J] {G : Graph V}
variable {P C B : V → Prop} {r : Int} {ρ σ l t n b : Rat} {f : V → Rat}

structure Issued (G : Graph V) (B C : V → Prop) (ρ l t n b : Rat)
    (f : V → Rat) : Prop extends Earned G B C ρ l t n b f where
  off : ∀ v, ¬ visits G B C ρ l v → f v=0

theorem Earned.mask (a : Earned G B C ρ l t n b f) :
    ∃ g, Issued G B C ρ l t n b g := by
  let A := visits G B C ρ l
  let g := fun v => if A v then f v else 0
  have same (v : V) (h : A v) : g v=f v := if_pos h
  have h := a.payment
  refine ⟨g,⟨⟨h.dis,?_,?_⟩,?_⟩,fun v p => if_neg p⟩
  · intro v p
    rw [same v p]
    exact h.nn v p
  · rw [qEq same]
    exact h.cost
  intro v p
  rw [same v p]
  exact a.bonus v p

theorem Issued.nn (a : Issued G B C ρ l t n b f) (v : V) : 0 ≤ f v := by
  by_cases p : visits G B C ρ l v
  · exact a.payment.nn v p
  rw [a.off v p]
  exact Rat.le_refl

theorem Issued.own (a : Issued G B C ρ l t n b f) {v : V} (h : B v) : f v=0 :=
  a.off v (fun p => p.1 h)

def collected (S : J → Prop) (F : J → V → Rat) (v : V) :=
  rows S (fun i => F i v)

theorem issueAll {S : J → Prop} {D E : J → V → Prop} {q u m k : J → Rat}
    (frame : Frame G P r) (order : num V = r*r+1)
    (numS : size S=r) (split : IsSplit (allV V) S D)
    (pρ : 0 < ρ) (uρ : ρ < 1) (unit : (r:Rat)*ρ=1) (pσ : 0 < σ)
    (offer : ∀ i, S i → ∃ f, Earned G (D i) (E i) ρ (q i) (u i) (m i) (k i) f) :
    ∃ F, (∀ i, S i → Issued G (D i) (E i) ρ (q i) (u i) (m i) (k i) (F i)) ∧
      (∀ v, 0 ≤ collected S F v) ∧ demanded G S D ρ σ (collected S F) := by
  have step (i : J) :
      ∃ f, S i → Issued G (D i) (E i) ρ (q i) (u i) (m i) (k i) f := by
    by_cases p : S i
    · obtain ⟨_,a⟩ := offer i p
      obtain ⟨f,g⟩ := a.mask
      exact ⟨f,fun _ => g⟩
    exact ⟨fun _ => 0,fun h => False.elim (p h)⟩
  let F := fun i => choose (step i)
  have a (i : J) (h : S i) : Issued G (D i) (E i) ρ (q i) (u i) (m i) (k i) (F i) :=
    choose_spec (step i) h
  let T := fun i => visits G (D i) (E i) ρ (q i)
  have eq : totalCredit S T F = collected S F := by
    funext v
    apply qEq
    intro i h
    by_cases g : T i v
    · rw [pos g,Rat.intCast_ofNat,Rat.one_mul]
    rw [(a i h).off v g,Rat.mul_zero]
  have pay (i : J) (h : S i) : Allowed G (D i) (T i) ρ (F i) := (a i h).payment
  refine ⟨F,a,?_,?_⟩
  · rw [←eq]
    exact creditNN pay
  rw [←eq]
  exact forcedDemand frame order numS split pρ uρ unit pσ pay

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.issueAll
