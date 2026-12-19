/- Derived from CopyLists.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760CopyPlain

noncomputable section
open Classical
namespace FixGraph.Front.Inversion
open FixGraph.Front.Replacement (pull subunion Tangents rows deficit)
set_option maxHeartbeats 4400000
set_option maxRecDepth 60000

private theorem narrower {q m d n r D Z : Int} {z t : Rat}
    (a : q*m ≤ q*Z)
    (b : q*Z ≤ (q-1)*d*d+q*(D+n*n*r*q*(q-1)))
    (c : (q:Rat)*(Z:Rat) ≤ ((q:Rat)-1)*(d:Rat)*(d:Rat)+(q:Rat)*
      (2*(d:Rat)*z+z*z+(n:Rat)*(n:Rat)*(r:Rat)*(((q:Rat)+t)*((q:Rat)+t)-(q:Rat)))) :
    let Q := (q:Rat)
    let H := (d:Rat)
    let E := (n:Rat)*(n:Rat)*(r:Rat)
    Q*(m:Rat) ≤ (Q-1)*H*H + Q*(E*Q*(Q-1) +
      min (D:Rat) (2*H*z+z*z+E*(2*Q*t+t*t))) := by
  intro Q H E
  have ab := Rat.intCast_le_intCast.mpr (Int.le_trans a b)
  simp only [Rat.intCast_mul,Rat.intCast_add,Rat.intCast_sub,Rat.intCast_ofNat] at ab
  have ac := Rat.intCast_le_intCast.mpr a
  rw [Rat.intCast_mul,Rat.intCast_mul] at ac
  let fee := 2*H*z+z*z+E*(2*Q*t+t*t)
  change Q*(m:Rat) ≤ (Q-1)*H*H + Q*(E*Q*(Q-1) + if (D:Rat)≤fee then (D:Rat) else fee)
  split <;> unfold fee Q H E at * <;> grind

variable {V U : Type} [Space V] [Space U]

theorem supportTotal (G : Graph V) (W P : V → Prop) (y : V) :
    size (homes G W P (sups G P y)) = supportSize G W P y := by
  have s := homeSplit G W (P:=P) (S:=sups G P y) (fun _ h => h.1)
  rw [←s.total]
  apply eq
  intro i
  unfold sups
  rw [both]
  grind

variable {G : Graph V} {P L W : V → Prop} {w : V → Rat}
variable {F : Graph (V × U)} {r : Int} {A : V × U → Prop} {y : V × U}

/-- Joint crossing estimate for an actual multiply supported point. The
same pair realizes the two smallest missed lists and both estimates.
The signed deficit d and both list sizes are in copy counts, and D is
the ordered count of added pairs in the full frozen graph. -/
theorem copyLists (b : Best F (fun z => W z.1) A)
    (sizeA : size A+size L ≤ r)
    (price : subunion G P L W r w F)
    (tangent : Tangents G r) (n : 0 < num U)
    (monoF : ∀ x y : V × U, G.adj x.1 y.1 → F.adj x y)
    (caps : ∀ i, L i → 1*w i ≤ 1)
    (m : multi F (fun z => W z.1) A y) :
    let X := fun z : V × U => W z.1
    let S := sups F A y
    let M := missed F X A y
    let q := (deg F A y:Rat)
    let d := ((deg F A y*(r*num U)-supportSize F X A y:Int):Rat)
    let E := (num U:Rat)*(num U:Rat)*(r:Rat)
    let D := ((vol F X-vol (pull G Prod.fst) X:Int):Rat)
    let z := (num U:Rat)*deficit G P L r w
    let t := rows L w
    ∃ i j, S i ∧ S j ∧ i≠j ∧
      (∀ a, S a → size (M i) ≤ size (M a)) ∧
      (∀ a, S a → a≠i → size (M j) ≤ size (M a)) ∧
      q*((2*size (M i)*size (M j):Int):Rat) ≤ (q-1)*d*d +
        q*(E*q*(q-1)+min D (2*d*z+z*z+E*(2*q*t+t*t))) := by
  intro X S M q d E D z t
  have sub (i : V × U) (hi : S i) : A i := hi.1
  have degree : size S=deg F A y := (degSize F A y).symm
  have posS : 0 < size S := by rw [degree]; have := m.2; omega
  have p := sizeMono sub
  have enough : size S+size L ≤ r := by omega
  have l := sz L
  obtain ⟨i,j,a,c,diff,f,g,h,u⟩ := firstTwo b m
  refine ⟨i,j,a,c,diff,f,g,?_⟩
  have p1 := copyPlain b tangent n monoF sub posS (by omega)
  have p2 := copyJoint b price caps enough sub posS
  have hit := Int.mul_le_mul_of_nonneg_left (Int.le_trans h u) (sz S)
  have win := narrower (z:=z) (t:=t) hit p1 p2
  have st : size (homes F X A S) = supportSize F X A y := supportTotal F X A y
  rw [degree,st] at win
  exact win

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.copyLists
