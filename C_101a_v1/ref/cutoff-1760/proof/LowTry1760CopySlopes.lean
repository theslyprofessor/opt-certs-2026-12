/- Derived from CopySlopes.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760AllPortions
import LowTry1760Copies
noncomputable section
open Classical Private617
namespace FixGraph.Front.Replacement
set_option maxHeartbeats 4200000
set_option maxRecDepth 60000

variable {V U : Type} [Space V] [Space U]
variable {G : Graph V} {W : V → Prop} {r k : Int}

omit [Space U] in
theorem slopePart (tangent : Tangents G r) (hk : 0 ≤ k) (kr : k ≤ r)
    (s : V → Rat) (part : ∀ x, W x → 0 ≤ s x ∧ s x ≤ 1) :
    2*((k:Rat)-1)*(r:Rat)*rows W s-(k:Rat)*((k:Rat)-1)*((r:Rat)*(r:Rat)+(r:Rat)) ≤
      pDebt G W s := by
  have d : SeparateAffine (pDebt G W) := by
    apply sumAff (F:=fun x s => rows W (fun y => s x*s y*(I (¬G.adj x y):Rat))) W
    intro x
    apply sumAff (F:=fun y s => s x*s y*(I (¬G.adj x y):Rat)) W
    intro y
    exact bilinearAff x y _ (by rintro rfl; simp [I,G.refl])
  have a : SeparateAffine (rows W) := by
    apply sumAff (F:=fun i s => s i) W
    intro i
    simpa only [Rat.mul_one] using linearAff i 1
  obtain ⟨t,ll,ht⟩ := corners (minusAff (mulAff (2*((k:Rat)-1)*(r:Rat)) a) d) s part
  let X := fun x => W x ∧ t x=1
  have sub : ∀ x, X x → W x := fun _ p => p.1
  have atW (x : V) (wx : W x) : t x=(I (X x):Rat) := by
    rcases ht x wx with e|e <;> simp [I,X,wx,e]
  have c := Rat.intCast_le_intCast.mpr (allSlopes tangent X k hk kr)
  simp only [pSize sub atW,pDebtExact sub atW] at ll
  unfold debt at ll
  simp only [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_sub,Rat.intCast_ofNat] at c ll
  grind

/-- All tangents on arbitrary copy subsets. The error at class count k
is n²rk(k−1) where n is the copy count. -/
theorem slopeCopies (tangent : Tangents G r) (hk : 0 ≤ k) (kr : k ≤ r)
    (n : 0 < num U) (A : V × U → Prop) :
    2*(k-1)*r*num U*size A - k*(k-1)*(r*r+r)*num U*num U ≤
      debt (pull G Prod.fst) A := by
  obtain ⟨s,hw,part⟩ := partLaw n A
  have sub : ∀ z, A z → allV V z.1 := fun _ _ => trivial
  have a := slopePart tangent hk kr s (W:=allV V) (fun x _ => part x)
  have b := Rat.mul_le_mul_of_nonneg_left a (qSquare (num U:Rat))
  apply Rat.intCast_le_intCast.mp
  simp only [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_sub,Rat.intCast_ofNat]
  rw [←scaleSize sub hw,←scaleDebt sub hw G]
  grind

end FixGraph.Front.Replacement
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.slopeCopies
