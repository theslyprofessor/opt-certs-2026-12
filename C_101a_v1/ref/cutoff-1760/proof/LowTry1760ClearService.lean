/- Derived from ClearService.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760BlockedService
import LowTry1760Denominator
import LowTry1760CapBasics
noncomputable section
open Classical
namespace FixGraph.Front.Replacement
set_option maxHeartbeats 4900000
set_option maxRecDepth 60000

variable {V U : Type} [Space V] [Space U]
variable {G : Graph V} {P O W skip : V → Prop}
variable {d m : V → Int}

theorem clearBoth (w t : V → Rat) :
    ∃ (N : Nat) (m d : V → Int), 0 < num (Fin N) ∧
       (∀ i, (num (Fin N):Rat)*w i=(m i:Rat)) ∧
       (∀ i, (num (Fin N):Rat)*t i=(d i:Rat)) := by
  obtain ⟨n,m,p,a⟩ := clearRows w
  obtain ⟨k,d,q,b⟩ := clearRows t
  refine ⟨n*k,fun i => num (Fin k)*m i,fun i => num (Fin n)*d i,?_,?_,?_⟩
  · rw [finNum] at p q ⊢
    rw [Int.natCast_mul]
    exact Int.mul_pos p q
  · intro i
    rw [Rat.intCast_mul,←a]
    simp only [finNum,Rat.intCast_natCast,Rat.natCast_mul]
    grind
  · intro i
    rw [Rat.intCast_mul,←b]
    simp only [finNum,Rat.intCast_natCast,Rat.natCast_mul]
    grind

/-- Both lost mass and column prices may be rational, with no rounding.
The witness count is the same in every row and for later sampling. -/
theorem rationalService (free : Free G (allV V) P) (subO : ∀ i, O i → P i)
    (oneLight : OneLight G O W) (w loss : V → Rat)
    (lo : ∀ i, O i → 0 ≤ w i) (pos : ∀ i, O i → 0 ≤ loss i)
    {R : Rat} (pr : 0 < R)
    (paid : ∀ i x, O i → W x → G.adj x i →
      (size (through G P W i x):Rat)*R ≤ (size (offeredList G P skip i x):Rat)*R*w i+loss i) :
    ∃ (N : Nat) (m d : V → Int) (f : V × Fin N → V), 0 < num (Fin N) ∧
       (∀ i, (num (Fin N):Rat)*w i=(m i:Rat)) ∧
       (∀ i, O i → (num (Fin N):Rat)*loss i=(d i:Rat)*R) ∧
       OfferedService G P O W skip m d f := by
  let t := fun i => if O i then loss i/R else 0
  obtain ⟨N,m,d,n,a,b⟩ := clearBoth w t
  have pn : 0 ≤ (num (Fin N):Rat) := Rat.intCast_nonneg.mpr (by omega)
  have e (i : V) (oi : O i) : (num (Fin N):Rat)*loss i=(d i:Rat)*R := by
    rw [←b,show t i=loss i/R from if_pos oi,Rat.mul_assoc,Rat.div_mul_cancel (by grind)]
  have pl (i : V) (oi : O i) : 0 ≤ m i := by
    apply Rat.intCast_nonneg.mp
    rw [←a]
    exact Rat.mul_nonneg pn (lo i oi)
  have pd (i : V) (_ : P i) : 0 ≤ d i := by
    apply Rat.intCast_nonneg.mp
    rw [←b]
    apply Rat.mul_nonneg pn
    unfold t
    split
    · rw [Rat.div_def]
      exact Rat.mul_nonneg (pos i (by assumption)) (Rat.le_of_lt (Rat.inv_pos.mpr pr))
    · exact Rat.le_refl
  have costs : BlockedPrefixes G P O W skip (num (Fin N)) m d := by
    intro i x oi wx edge
    have bound := Rat.mul_le_mul_of_nonneg_left (paid i x oi wx edge) pn
    apply Rat.intCast_le_intCast.mp
    apply canR pr
    rw [Rat.intCast_mul,Rat.intCast_add,Rat.intCast_mul,←a]
    have c := e i oi
    grind
  obtain ⟨f,h⟩ := serveBlocked free subO oneLight pl pd costs
  exact ⟨N,m,d,f,n,a,e,h⟩

end FixGraph.Front.Replacement
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.rationalService
