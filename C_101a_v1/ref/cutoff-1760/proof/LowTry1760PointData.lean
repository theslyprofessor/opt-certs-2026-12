/- Derived from PointData.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760LineGraph
import LowTry1760NormProduct
noncomputable section
open Classical
namespace FixGraph.Front.Inversion
open FixGraph.Front.Replacement (canR pull rows deficit)
set_option maxHeartbeats 6000000
set_option maxRecDepth 60000

variable {V U : Type} [Space V] [Space U]

structure Selected (G : Graph V) (W A : V → Prop) (y i j : V)
    (N : Int) (ρ x t peak cap : Rat) : Prop where
  s : sups G A y i
  f : sups G A y j
  ne : i≠j
  low : ∀ k, sups G A y k → size (missed G W A y i) ≤ size (missed G W A y k)
  left : (size (missed G W A y i):Rat)*ρ=((deg G A y:Rat)-1)*x
  right : (size (missed G W A y j):Rat)*ρ=((deg G A y:Rat)-1)*t
  nonneg : 0 ≤ x
  ord : x ≤ t
  limit : ((deg G A y:Rat)-1)*t ≤ cap
  gap : (deg G A y:Rat)*(N:Rat) - (supportSize G W A y:Rat) ≤ peak/ρ

variable {G : Graph V} {P L W : V → Prop} {r : Int} {w : V → Rat}
variable {F : Graph (V × U)} {A : V × U → Prop} {y : V × U}
variable {ρ R b peak D e n cap : Rat}

theorem LineGraph.totalUnit (g : LineGraph G P L W r w F A ρ R b peak D e n cap) :
    ((r*num U:Int):Rat)*ρ=1 := by
  rw [Rat.intCast_mul,Rat.mul_assoc,g.mass,g.unit]

theorem LineGraph.width (g : LineGraph G P L W r w F A ρ R b peak D e n cap)
    {i : V × U} (ai : A i) :
    (size (missed F (fun l => W l.1) A y i):Rat)*ρ ≤ cap := by
  let X := fun l : V × U => W l.1
  let S := fun l => l=i
  have incl (l : V × U) (p : S l) : A l := (show l=i from p).symm ▸ ai
  have one : size S=1 := sing i
  have h : size (homes F X A S) = size (home F X A i) := by
    have z := (homeSplit F X incl).total
    unfold S at z
    rw [onOne] at z
    exact z.symm
  have t := (g.gaps S incl).2.2
  change -(cap-1) ≤ ((size S*(r*num U)-size (homes F X A S):Int):Rat)*ρ at t
  rw [one,Int.one_mul,h,Rat.intCast_sub] at t
  have le : size (missed F X A y i) ≤ size (home F X A i) := sizeMono fun _ p => p.1
  have bnd := Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr le) (Rat.le_of_lt g.pos)
  have u := g.totalUnit
  change (size (missed F X A y i):Rat)*ρ ≤ cap
  grind

omit [Space U] in
theorem Selected.equal {H : Graph V} {Y T : V → Prop} {i j z : V} {f : V → V}
    {x t : Rat} {N : Int} (a : Selected H Y T z i j N ρ x t peak cap)
    (m : multi H Y T z) (c : Chooses H Y T f) :
    minWidth H Y T z (f z)=size (missed H Y T z i) := by
  obtain ⟨p,h,q⟩ := c z m
  exact Int.le_antisymm (q i a.s.1 a.s.2) (a.low (f z) ⟨p,h⟩)

theorem LineGraph.pointData (g : LineGraph G P L W r w F A ρ R b peak D e n cap)
    (m : multi F (fun z => W z.1) A y) :
    ∃ i j x t, Selected F (fun z => W z.1) A y i j (r*num U) ρ x t peak cap ∧
      crosses (deg F A y:Rat) x t peak e b D n := by
  let X := fun z : V × U => W z.1
  let S := sups F A y
  let q := (deg F A y:Rat)
  have q2 : 2 ≤ q := by simpa only [Rat.intCast_ofNat] using Rat.intCast_le_intCast.mpr m.2
  have h : 0 < q-1 := by grind
  obtain ⟨i,j,a,c,diff,lo,_,k⟩ := copyLists g.best g.space g.price g.tangent g.copies
    g.monoF g.caps m
  let u := (size (missed F X A y i):Rat)
  let v := (size (missed F X A y j):Rat)
  let x := u*ρ/(q-1)
  let t := v*ρ/(q-1)
  have dx : u*ρ=(q-1)*x := by
    unfold x
    rw [Rat.mul_comm (q-1),Rat.div_mul_cancel (by grind)]
  have dt : v*ρ=(q-1)*t := by
    unfold t
    rw [Rat.mul_comm (q-1),Rat.div_mul_cancel (by grind)]
  have nx : 0 ≤ x := by
    apply canR h
    have z := Rat.mul_nonneg (Rat.intCast_nonneg.mpr (sz (missed F X A y i)))
      (Rat.le_of_lt g.pos)
    change 0 ≤ u*ρ at z
    grind
  have ord : x ≤ t := by
    apply canR h
    have z := Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr (lo j c))
      (Rat.le_of_lt g.pos)
    change u*ρ ≤ v*ρ at z
    grind
  have upper : (q-1)*t ≤ cap := by
    rw [←dt]
    exact g.width c.1
  let d := ((deg F A y*(r*num U) - supportSize F X A y:Int):Rat)
  have sub (i : V × U) (p : S i) : A i := p.1
  have gaps := g.gaps S sub
  have s : size S=deg F A y := (degSize F A y).symm
  have szS : size (homes F X A S)=supportSize F X A y := supportTotal F X A y
  change let u := ((size S*(r*num U)-size (homes F X A S):Int):Rat)*ρ
         (-peak) ≤ u ∧ u ≤ peak ∧ -(cap-1) ≤ u at gaps
  rw [s,szS] at gaps
  have pd : d*ρ ≤ peak := gaps.2.1
  have sd : q*((r*num U:Int):Rat) - (supportSize F X A y:Rat) ≤ peak/ρ := by
    apply canR g.pos
    rw [Rat.div_mul_cancel (by have := g.pos; grind)]
    unfold d at pd
    rw [Rat.intCast_sub,Rat.intCast_mul] at pd
    exact pd
  refine ⟨i,j,x,t,⟨a,c,diff,lo,dx,dt,nx,ord,upper,sd⟩,?_⟩
  let E := (num U:Rat)*(num U:Rat)*(r:Rat)
  let z := (num U:Rat)*deficit G P L r w
  let B := ((vol F X - vol (pull G Prod.fst) X:Int):Rat)
  have ep : E*ρ*ρ=R := by
    calc
      _ = ((num U:Rat)*ρ)*((r:Rat)*((num U:Rat)*ρ)) := by unfold E; grind
      _ = _ := by rw [g.mass,g.unit,Rat.mul_one]
  have zp : z*ρ = deficit G P L r w*R := by unfold z; rw [←g.mass]; grind
  have raw : q*(2*u*v) ≤ (q-1)*d*d+
      q*(E*q*(q-1)+min B (2*d*z+z*z+E*(2*q*rows L w+rows L w*rows L w))) := by
    rw [Rat.intCast_mul,Rat.intCast_mul,Rat.intCast_ofNat] at k
    exact k
  exact normProduct (E:=E) (z:=z) (d:=d) (B:=B) q2 dx.symm dt.symm gaps.1 pd (by rw [ep]; exact g.eps)
    g.cost (by rw [zp]; exact g.land) g.count raw

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.LineGraph.pointData
