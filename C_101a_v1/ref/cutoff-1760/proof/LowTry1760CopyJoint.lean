/- Derived from CopyJoint.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760CopyPeaks
import LowTry1760Subunion

noncomputable section
open Classical
namespace FixGraph.Front.Inversion
open FixGraph.Front.Replacement (subunion pull rows deficit)
set_option maxHeartbeats 4200000
set_option maxRecDepth 60000

variable {V U J : Type} [Space V] [Space U] [Space J]

theorem privateVolume {F : Graph V} {S : J → Prop} {X : V → Prop}
    {C : J → V → Prop} (parts : IsSplit X S C)
    (positive : 0 < size S) (cl : ∀ i, S i → clique F (C i)) (R : Int) :
    size S * clashes F S C ≤
      -size S * beta F X R (size S) - (size S*R-size X)*(size S*R-size X) := by
  have n (i : J) (p : S i) : debt F (C i) = 0 := by
    rw [debt,cliqueVol (cl i p),Int.sub_self]
  have z : debtIn F S C = 0 := by
    rw [debtIn,onEq (g:=fun _ => 0) n,onConst,Int.mul_zero]
  have a := parts.account F R
  rw [z] at a
  have e := congrArg (fun v => size S * v) a
  have c := parts.cauchy positive R
  unfold beta
  grind

variable {G : Graph V} {P L W : V → Prop} {w : V → Rat}
variable {F : Graph (V × U)} {r : Int} {A S : V × U → Prop}

/-- T1 with all original crossing edges retained and all signs exact.
The full volume increase, including added pairs inside a private part,
is charged just once in the input via subunion at multiplier one. -/
theorem copyJoint (b : Best F (fun z => W z.1) A)
    (price : subunion G P L W r w F)
    (caps : ∀ i, L i → 1*w i ≤ 1)
    (enough : size S+size L ≤ r)
    (sub : ∀ i, S i → A i) (nonempty : 0 < size S) :
    let n := (num U:Rat)
    let X := homes F (fun z => W z.1) A S
    let R := r*num U
    let q := (size S:Rat)
    let d := ((size S*R-size X:Int):Rat)
    let z := n*deficit G P L r w
    let t := rows L w
    q*(clashes F S (home F (fun y => W y.1) A):Rat) ≤
      (q-1)*d*d + q*(2*d*z+z*z+n*n*(r:Rat)*((q+t)*(q+t)-q)) := by
  intro n X R q d z t
  let W' := fun y : V × U => W y.1
  let B := pull G (@Prod.fst V U)
  have s : IsSplit X S (home F W' A) := homeSplit F W' sub
  have cl (i : V × U) (p : S i) : clique F (home F W' A i) := cliqueHome b i (sub i p)
  have e := Rat.intCast_le_intCast.mpr (privateVolume s nonempty cl R)
  rw [Rat.intCast_mul,Rat.intCast_sub,Rat.intCast_mul,Rat.intCast_neg,Rat.intCast_mul] at e
  have subW (y : V × U) (p : X y) : W y.1 := by
    obtain ⟨i,_,h⟩ := p
    exact h.1
  have h := price X subW (size S) (sz _) enough 1 Rat.le_refl caps
  simp only [Rat.one_mul] at h
  have dx : ((size X-size S*(r*num U):Int):Rat) = -d := by
    unfold d R
    rw [Rat.intCast_sub,Rat.intCast_sub]
    grind
  rw [dx] at h
  have fee : -(beta F X R (size S):Rat) ≤
      (-d-z)*(-d-z)+n*n*(r:Rat)*((q+t)*(q+t)-q) := by
    have delta : (beta B X R (size S):Rat)-(vol F X:Rat)+(vol B X:Rat) =
        (beta F X R (size S):Rat) := by
      unfold beta
      simp only [Rat.intCast_sub]
      grind
    change (vol F X:Rat)-(vol B X:Rat) ≤
      (beta B X R (size S):Rat) + (-d-z)*(-d-z)+n*n*(r:Rat)*((q+t)*(q+t)-q) at h
    grind
  have mul := Rat.mul_le_mul_of_nonneg_left fee (show 0≤q from Rat.intCast_nonneg.mpr (sz _))
  change q*(clashes F S (home F W' A):Rat) ≤ -q*(beta F X R (size S):Rat)-d*d at e
  change q*(clashes F S (home F W' A):Rat) ≤ _
  grind

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.copyJoint
