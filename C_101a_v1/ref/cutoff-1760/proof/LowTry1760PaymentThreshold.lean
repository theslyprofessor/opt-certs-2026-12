/- Derived from PaymentThreshold.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760LightGuard
import LowTry1760Issue
import LowTry1760PrefixW

/-! One threshold is chosen per light row before any prescriptions.
    The short-list estimates can use the same inequality at all demands. -/
noncomputable section
open Classical Private617 FixGraph.Front.Inversion FixGraph.Front.Replacement
namespace FixGraph.Front.Extension
set_option maxHeartbeats 3500000

variable {V : Type} [Space V] {G : Graph V} {P W : V → Prop}
variable {ρ e l : Rat} {v : Row} {i : V}

def ramp (v : Row) (e z : Rat) := v.a*max 0 (z-2*lower v e)

structure Chosen (G : Graph V) (P W : V → Prop) (i : V) (v : Row) (ρ e l : Rat) : Prop where
  low : lower v e ≤ l
  high : l ≤ v.l
  cap : ∀ x, demand G W i x → missed G (sole G P i) ρ x ≤ v.V →
    v.Q*(l-lower v e) ≤ ramp v e (missed G (sole G P i) ρ x)
  witness : l < v.l → ∃ x, demand G W i x ∧ missed G (sole G P i) ρ x ≤ v.V ∧
    v.a*(missed G (sole G P i) ρ x - 2*lower v e) ≤ v.Q*(l-lower v e)

theorem chooseThreshold (G : Graph V) (P W : V → Prop) (i : V)
    (g : LightGuard v e) (pρ : 0 ≤ ρ) : ∃ l, Chosen G P W i v ρ e l := by
  let z := missed G (sole G P i) ρ
  let S := fun x => demand G W i x ∧ z x ≤ v.V
  by_cases h : ∃ x, S x
  · obtain ⟨x,px,m⟩ := minOn (P:=S) (width G P i) h
    have s (y : V) (p : S y) : z x ≤ z y :=
      Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr (m y p)) pρ
    have up := g.high
    have a := g.pa
    have b := g.pQ
    let t := ramp v e (z x)/v.Q
    have mul : t*v.Q = ramp v e (z x) := Rat.div_mul_cancel (by grind)
    have pos : 0 ≤ t := by
      have q : 0 ≤ ramp v e (z x) :=
        Rat.mul_nonneg (Rat.le_of_lt a) (maxBoth _ _).1
      exact Rat.le_of_mul_le_mul_right (by grind) b
    let l := min v.l (lower v e+t)
    have caps := minCaps v.l (lower v e+t)
    have low : lower v e ≤ l := leMinCaps up (by grind)
    refine ⟨l,low,caps.1,?_,?_⟩
    · intro y wy sy
      have lin := Rat.mul_le_mul_of_nonneg_left caps.2 (Rat.le_of_lt b)
      have w := s y ⟨wy,sy⟩
      have alt : max 0 (z x-2*lower v e) ≤ max 0 (z y-2*lower v e) := by
        obtain ⟨l₁,l₂⟩ := maxBoth (0:Rat) (z y-2*lower v e)
        change (if 0 ≤ z x-2*lower v e then z x-2*lower v e else 0) ≤ _
        split <;> grind
      have rm : ramp v e (z x) ≤ ramp v e (z y) :=
        Rat.mul_le_mul_of_nonneg_left alt (Rat.le_of_lt a)
      change v.Q*(l-lower v e) ≤ ramp v e (z y)
      unfold l
      grind
    intro d
    have eq : l=lower v e+t := by
      change (if v.l ≤ lower v e+t then v.l else lower v e+t)=lower v e+t
      change (if v.l ≤ lower v e+t then v.l else lower v e+t)<v.l at d
      split <;> grind
    have h : v.a*(z x-2*lower v e) ≤ ramp v e (z x) :=
      Rat.mul_le_mul_of_nonneg_left (maxBoth _ _).2 (Rat.le_of_lt a)
    refine ⟨x,px.1,px.2,?_⟩
    change v.a*(z x-2*lower v e) ≤ v.Q*(l-lower v e)
    rw [eq]
    grind
  refine ⟨v.l,g.high,Rat.le_refl,?_,fun d => by grind⟩
  exact fun x p u => False.elim (h ⟨x,p,u⟩)

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.chooseThreshold
