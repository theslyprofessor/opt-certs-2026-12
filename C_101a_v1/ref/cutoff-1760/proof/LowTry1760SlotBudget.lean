/- Derived from SlotBudget.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760SlotQuota
import LowTry1760TightLoad

noncomputable section
open Classical Private617
namespace FixGraph.Front.Extension
open Replacement Inversion
set_option maxHeartbeats 5000000
set_option maxRecDepth 61000

variable {V : Type} [Space V] {G : Graph V} {L P W : V → Prop}
variable {v : Row} {j p e B u a x t : Rat} {prev : Nat}
variable {l m d : V → Rat}

theorem markedCapOne (ok : rowOK v 1760 prev B = true)
    (jp : j=1 ∧ p=v.p1 ∨ j=2 ∧ p=v.p2) : (load v (1/1760) j p).cap ≤ 1 := by
  simp only [rowOK,Bool.and_eq_true,decide_eq_true_eq,sparse,Rat.natCast_ofNat] at ok
  obtain ⟨_,_,_,_,_,_,_,_,_,nr,_,_,_,_,pa,pm,_,w,ll,y,tb,_,_,_,_,_,_,
       _,p0,p1,p2,q,_,_,_,_,_,_,_,_,_,scale,one,two⟩ := ok.1.1.1.1
  rcases jp with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Rat.le_of_lt one
  exact Rat.le_of_lt two

def serviceRates (v : Row) (e j p : Rat) (l d m : V → Rat) :=
  fun i => serviceRate v e j p (l i) (d i) (m i)

/-- Both prices apply to the same rows. In the linear price retain the
signed volume t of the actual W instead of replacing it by its upper bound. -/
theorem serviceSum (g : Marked v e j p) (guard : ZeroGuards v e)
    (upper : t ≤ x) (account : rows L (fun i => d i+m i) ≤ 1+t-u)
    (nn : 0 ≤ rows L d) (short : rows L d ≤ a) (l : V → Rat) :
    let τ := load v e j p
    let M := serviceRates v e j p l d m
    rows L M ≤ Qload τ (1+x-u) a ∧ rows L M ≤ τ.c*(1+t-u) := by
  intro τ M
  obtain ⟨_,base,_,c⟩ := g.positive guard
  have upper' : 1+t-u ≤ 1+x-u := by grind
  have unit : rows L M ≤ τ.c*(1+t-u) := by
    apply Rat.le_trans _ (Rat.mul_le_mul_of_nonneg_left account c)
    rw [←qMul]
    exact qMono (fun i _ => (linearLimits v e j p (l i) (d i) (m i)).1)
  refine ⟨leMinCaps (Rat.le_trans unit (Rat.mul_le_mul_of_nonneg_left upper' c)) ?_,unit⟩
  let N := max 0 (τ.perA-τ.base)
  have fee : rows L M ≤ rows L (fun i => τ.base*m i+τ.perA*d i) :=
    qMono (fun i _ => (linearLimits v e j p (l i) (d i) (m i)).2)
  rw [qAdd,qMul,qMul] at fee
  have m1 := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans account upper') base
  rw [qAdd] at m1
  have n0 : 0 ≤ N := (maxBoth _ _).1
  have m2 := Rat.mul_le_mul_of_nonneg_left short n0
  have diff : τ.perA-τ.base ≤ N := (maxBoth _ _).2
  change rows L M ≤ τ.base*(1+x-u)+N*a
  change τ.base*(rows L d + rows L m) ≤ τ.base*(1+x-u) at m1
  have m3 := Rat.mul_le_mul_of_nonneg_right diff nn
  grind

end FixGraph.Front.Extension
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.markedCapOne
set_option pp.fullNames true in
#print axioms FixGraph.Front.Extension.serviceSum
