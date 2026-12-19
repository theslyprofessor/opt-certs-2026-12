/- Derived from FlatCharge.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760LightRates
noncomputable section
open Classical Private617
namespace FixGraph.Front.Inversion
open FixGraph.Front.Replacement
set_option maxHeartbeats 6500000
set_option maxRecDepth 62000

variable {V : Type} [Space V] {G : Graph V}
variable {P L H W S T O A D : V → Prop} {B : V → V → Prop}
variable {R U e eta high b a g Q cap total K land j k : Rat} {r : Int}
variable {M v : V → Rat} {x y : V}

theorem heavyOther (n : 2 ≤ size H) (l : H x) : ∃ y, H y ∧ x≠y := by
  have t := cutSize (dropPoint H x l)
  rw [show size (fun i => i=x)=1 from sing x] at t
  obtain ⟨y,h,nx⟩ := someP (P:=fun i => H i ∧ i≠x) (by omega)
  exact ⟨y,h,Ne.symm nx⟩

def sumCharge (a K high e j eta Q land : Rat) :=
  max (sq high) (sq (eta+(j*a+land))-j*sq a)+e*(sq (K+j+Q)-K-j)

private theorem chargeUnit (w : Rat) : w/1=w := by
  have a : w/1*1=w := Rat.div_mul_cancel (by grind)
  rw [Rat.mul_one] at a
  exact a

theorem flatForm (k₀ : k=0 ∨ k=1) :
    tierBill U e eta high K Q land a 1 1 1 1 k =
      U+sumCharge a K high e (1+k) eta Q land/2 := by
  unfold tierBill sumCharge
  simp only [Rat.one_mul,chargeUnit]
  have sk : sq k=k := by unfold sq; grind
  rw [show eta+land+a+k*a=eta+((1+k)*a+land) by grind,
      show sq (eta+((1+k)*a+land))-sq a-sq (k*a)=
        sq (eta+((1+k)*a+land))-(1+k)*sq a by unfold sq; grind,
      show 1+1+(K-2)+Q+1+k=K+(1+k)+Q by grind,sk]
  unfold sq
  grind

def fullCross (G : Graph V) (P L S : V → Prop) (B : V → V → Prop) (M : V → Rat) (R : Rat) :=
  crossing G P L B (assignedRate L S M (fun _ => 1) 1) R

theorem Allocation.flat (h : Allocation G P L H W S B M r R U e eta high b a g Q cap total)
    (n : 2 ≤ size H) (choice : (j=1 ∧ size S ≤ 1) ∨ j=2)
    (cost : min (a*Q) (cap*total) ≤ land) :
    fullCross G P L S B M R ≤ U+sumCharge a (size H:Rat) high e j eta Q land/2 := by
  obtain ⟨i,hi⟩ := someP (P:=H) (by omega)
  obtain ⟨l,hl,ne⟩ := heavyOther n hi
  have k₀ : j-1=0 ∨ j-1=1 := by grind
  obtain ⟨A,D,hc⟩ := h.reserve (v:=fun _ => 1) (j:=1) (k:=j-1)
    (t:=1) (u:=1) (q:=1) (fun _ _ => by grind) (by grind) (by grind) (by grind)
    hi hl ne rfl rfl (fun _ _ _ _ => rfl) (by grind) (by grind) (by grind)
  have cost' : Charges G P L H W (restLights L S) A D B r
      (assignedRate L S M (fun _ => 1) 1) i l R U e eta high Q land a 1 1 1 1 (j-1) :=
    {hc with landO := ⟨hc.landO.1,Rat.le_trans hc.landO.2 cost⟩}
  have out := cost'.bound (v:=1) (by grind) (by unfold sq; grind)
  rw [flatForm k₀,show 1+(j-1)=j by grind] at out
  exact out

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.Allocation.flat
