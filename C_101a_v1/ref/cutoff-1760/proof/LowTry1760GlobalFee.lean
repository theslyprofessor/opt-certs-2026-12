/- Derived from GlobalFee.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760FeeGraph
noncomputable section
open Classical Private617
namespace FixGraph.Front.Replacement
set_option maxHeartbeats 4800000
set_option maxRecDepth 60000

variable {V U : Type} [Space V] [Space U]
variable {G : Graph V} {P L W : V → Prop} {F : Graph (V × U)}
variable {r k : Int} {w : V → Rat} {ρ R M x eta e count width : Rat}

def globalGap (G : Graph V) (F : Graph (V × U)) (W : V → Prop)
    (r k : Int) (M ρ : Rat) :=
  let A := fun z : V × U => W z.1
  let H := pull G (@Prod.fst V U)
  M*(((vol F A:Rat)-(vol H A:Rat))*ρ*ρ) - (beta H A (r*num U) k:Rat)*ρ*ρ

/-- Numeric inequality underlying both choices of the second pass
budget. The hypotheses concern only actual total load, its first
deficit moment, and the window of the same original residual. -/
theorem globalFee (price : subunion G P L W r w F)
    (space : k+size L ≤ r) (small : 1 ≤ k)
    (large : 1 ≤ M) (caps : ∀ i, L i → M*w i ≤ 1)
    (hρ : (num U:Rat)*ρ=R) (unit : (r:Rat)*R=1) (nn : 0 ≤ R) (re : R ≤ e)
    (px : ((size W-k*r:Int):Rat)*R ≤ x)
    (pe : -eta ≤ ((size W-k*r:Int):Rat)*R)
    (sum : 0 ≤ M*rows L w ∧ M*rows L w ≤ count)
    (land : 0 ≤ M*(deficit G P L r w*R) ∧ M*(deficit G P L r w*R) ≤ width) :
    globalGap G F W r k M ρ ≤ feeNumer 1 x eta width count (k:Rat) e := by
  let A := fun z : V × U => W z.1
  let H := pull G (@Prod.fst V U)
  let m := (size A-k*(r*num U):Int)
  let b := (beta H A (r*num U) k:Rat)
  let f := (vol F A:Rat)-(vol H A:Rat)
  have p := price A (fun _ h => h) k (by omega) space M large caps
  have small' : (1:Rat) ≤ (k:Rat) := Rat.intCast_le_intCast.mpr small
  have pn : ((num U:Rat)*(num U:Rat)*(r:Rat))*ρ*ρ=R := by
    calc
      _ = ((num U:Rat)*ρ)*((r:Rat)*((num U:Rat)*ρ)) := by grind
      _ = _ := by rw [hρ,unit,Rat.mul_one]
  have z : -(m:Rat)*ρ= -(((size W-k*r:Int):Rat)*R) := by
    unfold m A
    rw [allCopies,←hρ]
    simp only [Rat.intCast_sub,Rat.intCast_mul]
    grind
  have t := scaleLand hρ r w G P L M
  let D := (num U:Rat)*deficit G P L r (fun i => M*w i)
  let T := rows L (fun i => M*w i)
  have one : M*1*f ≤ 1*b+(1*(-(m:Rat))+D)*(1*(-(m:Rat))+D)-1*1*0+
        ((num U:Rat)*(num U:Rat)*(r:Rat))*((1*(k:Rat)+T)*(1*(k:Rat)+T)-1*1*(k:Rat)) := by
    change M*f ≤ b+((m:Rat)-D)*((m:Rat)-D)+
      ((num U:Rat)*(num U:Rat)*(r:Rat))*(((k:Rat)+T)*((k:Rat)+T)-(k:Rat)) at p
    grind
  have fee := feeScale (E:=(num U:Rat)*(num U:Rat)*(r:Rat)) (ρ:=ρ)
    (x:=x) (eta:=eta) (count:=count) (width:=width) (S:=-(m:Rat)) (D:=D) (T:=T)
    small' (show (0:Rat) ≤ 1 by grind)
    (by rw [pn]; exact nn) (by rw [pn]; exact re)
    (by rw [z]; grind) (by rw [z]; grind)
    (by unfold D; rw [t]; exact land.1) (by unfold D; rw [t]; exact land.2)
    (by unfold T; rw [qMul]; exact sum.1) (by unfold T; rw [qMul]; exact sum.2)
    (G:=0) Rat.le_refl one
  change M*(f*ρ*ρ)-b*ρ*ρ ≤ _
  grind

end FixGraph.Front.Replacement
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.globalFee
