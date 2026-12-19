/- Derived from Issue.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760QuotaCore

/-! Issue nonlinear credit once for all later deficient-point tests. -/
noncomputable section
open Classical FixGraph.Front.Inversion FixGraph.Front.Replacement
namespace FixGraph.Front.Extension
set_option maxHeartbeats 3500000

variable {V : Type} [Space V] {G : Graph V} {P B C D : V → Prop}
variable {r : Int} {ρ n b d t l e : Rat} {f : V → Rat}

def touches (G : Graph V) (C : V → Prop) (ρ : Rat) (v : V) := (deg G C v:Rat)*ρ

def visits (G : Graph V) (B C : V → Prop) (ρ l : Rat) (v : V) :=
  ¬ B v ∧ l ≤ touches G C ρ v

structure Earned (G : Graph V) (B C : V → Prop) (ρ l t n b : Rat)
    (f : V → Rat) : Prop where
  payment : Allowed G B (visits G B C ρ l) ρ f
  bonus : ∀ v, visits G B C ρ l v → rebated n b (touches G C ρ v-l) (f v-t)

theorem touchEq (G : Graph V) (C : V → Prop) (ρ : Rat) (v : V) :
    touches G C ρ v + missed G C ρ v = (size C:Rat)*ρ := by
  unfold touches missed
  rw [splitMissing G C v,Rat.intCast_add]
  grind

theorem touchSub (G : Graph V) (pρ : 0 ≤ ρ) (sub : ∀ v, C v → D v) (v : V) :
    touches G C ρ v + missed G D ρ v ≤ (size D:Rat)*ρ := by
  have mono : deg G C v ≤ deg G D v := by
    rw [degSize,degSize]
    exact sizeMono fun x h => ⟨sub x h.1,h.2⟩
  have u : touches G C ρ v ≤ touches G D ρ v :=
    Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr mono) pρ
  have := touchEq G D ρ v
  grind

/-- C measures contacts, D certifies the quota and B is the primary row.
    Full light uses C=D, discounted uses D=B and heavy uses C=D=B. -/
theorem issue (frame : Frame G P r) (pρ : 0 ≤ ρ) (unit : (r:Rat)*ρ=1)
    (sub : ∀ v, C v → D v) (inside : ∀ v, D v → B v)
    (pd : 0 < d) (bd : d ≤ b) (pn : 0 ≤ n) (pt : 0 ≤ t)
    (funds : slack2 G D ρ ≤ 2*n*d)
    (guard : (size D:Rat)*ρ+d+n/2+ρ ≤ 1+l)
    (room : (size B:Rat)*ρ+t+(n+ρ)/2 ≤ 1+l) :
    ∃ f : V → Rat, Earned G B C ρ l t n b f := by
  let x := fun v => touches G C ρ v-l
  have nn (v : V) (h : visits G B C ρ l v) : 0 ≤ x v := by
    have := h.2
    unfold x
    grind
  have core : Core G D (visits G B C ρ l) ρ n d x := by
    refine ⟨fun v p q => q.1 (inside v p),pd,pn,funds,nn,?_⟩
    intro v _
    have := touchSub G pρ sub v
    unfold x
    grind
  have cap (v : V) (_ : visits G B C ρ l v) :
      t+x v + missed G B ρ v + (n-ρ)/2 ≤ 1-ρ := by
    have := touchSub G pρ (C:=C) (D:=B) (fun w p => inside w (sub w p)) v
    unfold x
    grind
  obtain ⟨y,s,allow⟩ := core.credits frame pρ unit bd (fun _ p a => a.1 p) pt cap
  refine ⟨fun v => t+y v,allow,?_⟩
  intro v h
  rw [show t+y v-t=y v by grind]
  exact s v h

theorem Earned.floor (a : Earned G B C ρ l t n b f)
    {v : V} (h : visits G B C ρ l v) :
    t ≤ f v ∧ touches G C ρ v ≤ f v + (l-t) := by
  have := (a.bonus v h).1
  have := h.2
  grind

theorem Earned.ceiling (a : Earned G B C ρ l t n b f)
    {v : V} (out : ¬B v) :
    touches G C ρ v ≤ max l (f v+(l-t)) := by
  change touches G C ρ v ≤ if l ≤ f v+(l-t) then f v+(l-t) else l
  by_cases q : l ≤ touches G C ρ v
  · have := (a.floor (v:=v) ⟨out,q⟩).2
    split <;> grind
  split <;> grind

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.issue
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.Earned.floor
