/- Derived from Clan.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760Subunion
import LowTry1760Selector
import LowTry1760Packed
noncomputable section
open Classical Private617
namespace FixGraph.Front.Replacement
set_option maxHeartbeats 4400000
set_option maxRecDepth 60000

variable {V U J : Type} [Space V] [Space U] [Space J]
variable {G : Graph V} {P L W : V → Prop} {F : Graph (V × U)}
variable {w : V → Rat} {r : Int} {M α : Rat}
variable {C : J → V × U → Prop} {S : J → Prop}

/-- Ordered-pair form of C1. This does not require a partition into
cliques. Empty classes, signed deficits and classes containing copies
of a repeated original all obey the same estimate. -/
theorem cOne (price : subunion G P L W r w F) (sep : separated S C)
    (inside : ∀ i z, S i → C i z → W z.1) (space : size S+size L ≤ r)
    (large : 1 ≤ M) (caps : ∀ i, L i → M*w i ≤ 1) :
    let n := (num U:Rat)
    let B := pull G (@Prod.fst V U)
    let d := fun i => r*num U-size (C i)
    let t := rows L (fun i => M*w i)
    let z := n*deficit G P L r (fun i => M*w i)
    M*((vol F (pool S C):Rat)-(vol B (pool S C):Rat)) ≤
      (onS S (fun i => debt B (C i)):Rat) +
      ((onS S d:Rat)+z)*((onS S d:Rat)+z) -
      (onS S (fun i => d i*d i):Rat) +
      n*n*(r:Rat)*(((size S:Rat)+t)*((size S:Rat)+t)-(size S:Rat)) := by
  intro n B d t z
  have within (u : V × U) (p : pool S C u) : W u.1 := by
    obtain ⟨i,h,e⟩ := p
    exact inside i u h e
  have pay := price (pool S C) within (size S) (sz _) space M large caps
  have h := Rat.intCast_le_intCast.mpr (poolBeta sep B (r*num U))
  rw [Rat.intCast_add] at h
  have e : ((size (pool S C) - size S * (r*num U):Int):Rat) = -(onS S d:Rat) := by
    unfold d
    rw [onSub,onConst,←poolSize sep,Rat.intCast_sub,Rat.intCast_sub]
    grind
  dsimp only at pay
  rw [e] at pay
  unfold n B d t z at *
  grind

/-- Average over arbitrary subfamilies with inclusion parameter α.
For an actual split the first sum prices all added edges inside the
classes. Keeping the negative diagonal permits subsequent sharpening. -/
theorem cTwo (price : subunion G P L W r w F) (sep : separated S C)
    (extendsG : ∀ x y : V × U, G.adj x.1 y.1 → F.adj x y)
    (inside : ∀ i z, S i → C i z → W z.1) (space : size S+size L ≤ r)
    (large : 1 ≤ M) (caps : ∀ i, L i → M*w i ≤ 1)
    (lo : 0 ≤ α) (hi : α ≤ 1) :
    let n := (num U:Rat)
    let B := pull G (@Prod.fst V U)
    let d := fun i => r*num U-size (C i)
    let t := rows L (fun i => M*w i)
    let z := n*deficit G P L r (fun i => M*w i)
    selIneq S M z t (n*n*(r:Rat)) (fun i => vol F (C i)-vol B (C i))
      (fun i => debt B (C i)) d α := by
  intro n B d t z
  refine averageClasses ?_ lo hi
  intro A sub
  have dis : separated A C := fun i j x a b => sep i j x (sub i a) (sub j b)
  have szA := sizeMono sub
  have one := cOne price dis (fun i u h => inside i u (sub i h)) (by omega) large caps
  have h := Rat.intCast_le_intCast.mpr (poolDelta (G:=B) dis extendsG)
  rw [Rat.intCast_sub] at h
  have p := Rat.mul_le_mul_of_nonneg_left h (show 0 ≤ M by grind)
  unfold selIneq
  simp only [Rat.one_mul,Rat.mul_one]
  exact Rat.le_trans p one

end FixGraph.Front.Replacement
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.cOne
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.cTwo
