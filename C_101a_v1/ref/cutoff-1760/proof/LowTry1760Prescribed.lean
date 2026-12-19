/- Derived from Prescribed.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760MinimumParts
import RatRows

/-! Either a row has a prescribed singleton or pair, or its nonedges
    can all be paid for by the credits of its own vertices. -/
noncomputable section
open Classical FixGraph.Front.Inversion FixGraph.Front.Replacement
namespace FixGraph.Front.Extension
set_option maxHeartbeats 2600000

variable {V J : Type} [Space V] [Space J]

/-- The two summation spaces can differ. -/
theorem turnRows (S : V → Prop) (T : J → Prop) (f : V → J → Rat) :
    rows S (fun x => rows T (f x)) = rows T (fun j => rows S (fun x => f x j)) := by
  change racc S (fun x => rows T (f x)) Space.points =
    rows T (fun j => racc S (fun x => f x j) Space.points)
  induction (Space.points (V:=V)) with
  | nil => simp [racc,qConst]
  | cons x xs ih => simp only [racc,ih,qAdd,qMul]

def missed (G : Graph V) (B : V → Prop) (ρ : Rat) (x : V) : Rat :=
  (size (misses G B x):Rat)*ρ

def deficient (G : Graph V) (B : V → Prop) (ρ : Rat) (F : V → Rat) (x : V) : Prop :=
  B x ∧ F x < missed G B ρ x

def onePoint (G : Graph V) (B : V → Prop) (ρ σ : Rat) (F : V → Rat) : Prop :=
  ∃ x, deficient G B ρ F x ∧ σ ≤ missed G B ρ x

def twoPoints (G : Graph V) (B : V → Prop) (ρ σ : Rat) (F : V → Rat) : Prop :=
  ∃ x y, deficient G B ρ F x ∧ deficient G B ρ F y ∧ ¬ G.adj x y ∧
    missed G B ρ x < σ ∧ missed G B ρ y < σ ∧ F x + F y < σ

/-- Reverse all ordered nonedges, including the restrictions to the row. -/
theorem reverseMiss (G : Graph V) (B : V → Prop) (w : V → Rat) :
    rows B (fun x => rows (misses G B x) w) =
    rows B (fun x => (size (misses G B x):Rat)*w x) := by
  have sub (x y : V) (h : misses G B x y) : B y := h.1
  have t (x : V) (_ : B x) := qRestrict (sub x) w
  rw [qEq t,turnRows]
  apply qEq
  intro y py
  have e := qConst (misses G B y) (w y)
  rw [←e,qRestrict (sub y)]
  apply qEq
  intro x px
  have a : misses G B x y ↔ misses G B y x :=
    ⟨fun h => ⟨px,fun k => h.2 (G.sym k)⟩,fun h => ⟨py,fun k => h.2 (G.sym k)⟩⟩
  rw [propext a]

variable {G : Graph V} {B : V → Prop} {F w : V → Rat} {ρ σ : Rat}

theorem coverCost (pair : ∀ x y, B x → B y → ¬ G.adj x y → σ ≤ w x + w y) :
    (debt G B:Rat)*σ ≤ 2*rows B (fun x => (size (misses G B x):Rat)*w x) := by
  have atX (x : V) (px : B x) : (size (misses G B x):Rat)*σ ≤
      (size (misses G B x):Rat)*w x + rows (misses G B x) w := by
    have h := qMono (L:=misses G B x) (f:=fun _ => σ) (g:=fun y => w x+w y)
      (fun y py => pair x y px py.1 py.2)
    rw [qConst,qAdd,qConst] at h
    exact h
  have h := qMono atX
  rw [qRight,qCast,←debtSum,qAdd,reverseMiss] at h
  grind

/-- No division by σ or a possibly zero missed mass is required.
    The weights are scaled by σ, so a nondeficient vertex costs σ. -/
theorem rowFallback (pρ : 0 ≤ ρ) (pσ : 0 < σ)
    (nonneg : ∀ x, B x → 0 ≤ F x)
    (one : ¬ onePoint G B ρ σ F) (two : ¬ twoPoints G B ρ σ F) :
    ρ*(debt G B:Rat) ≤ 2*rows B F := by
  let w := fun x => if deficient G B ρ F x then F x else σ
  have small (x : V) (d : deficient G B ρ F x) : missed G B ρ x < σ := by
    apply Classical.byContradiction
    intro h
    exact one ⟨x,d,by grind⟩
  have nn (x : V) (px : B x) : 0 ≤ w x := by
    have := nonneg x px
    unfold w
    split <;> grind
  have paid (x : V) (px : B x) :
      ρ*((size (misses G B x):Rat)*w x) ≤ σ*F x := by
    by_cases d : deficient G B ρ F x
    · have u := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt (small x d)) (nonneg x px)
      unfold missed at u
      rw [show w x=F x from if_pos d]
      grind
    have u : missed G B ρ x ≤ F x := by
      apply Classical.byContradiction
      intro h
      exact d ⟨px,by grind⟩
    have h := Rat.mul_le_mul_of_nonneg_left u (Rat.le_of_lt pσ)
    unfold missed at h
    rw [show w x=σ from if_neg d]
    grind
  have pair (x y : V) (px : B x) (py : B y) (n : ¬ G.adj x y) : σ ≤ w x+w y := by
    by_cases dx : deficient G B ρ F x
    · by_cases dy : deficient G B ρ F y
      · rw [show w x=F x from if_pos dx,show w y=F y from if_pos dy]
        apply Classical.byContradiction
        intro h
        exact two ⟨x,y,dx,dy,n,small x dx,small y dy,by grind⟩
      rw [show w y=σ from if_neg dy]
      have := nn x px
      grind
    rw [show w x=σ from if_neg dx]
    have := nn y py
    grind
  have a := Rat.mul_le_mul_of_nonneg_left (coverCost pair) pρ
  have b := qMono paid
  rw [qMul,qMul] at b
  apply Rat.le_of_mul_le_mul_left _ pσ
  grind

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.rowFallback
