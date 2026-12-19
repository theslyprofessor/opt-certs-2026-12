/- Derived from FrameSetup.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760FeedbackCopies
import LowTry1760RateFrame
import LowTry1760Attained
import LowTry1760FirstWindow

noncomputable section
open Classical Private617
namespace FixGraph.Front.Replacement
open FixGraph.Front.Inversion
set_option maxHeartbeats 6200000
set_option maxRecDepth 58000

theorem etaNN {A u t : Rat} (pa : 0 ≤ A) (su : u ≤ 1) (pt : 0 < t) (ut : t ≤ 1) :
    let p := 1/t
    0 ≤ min (A*(p-1)) ((1-u)*(1-1/p)) := by
  intro p
  have one : (1:Rat) ≤ p := by
    apply canR pt
    rw [Rat.one_mul]
    unfold p
    rw [Rat.div_mul_cancel (by grind)]
    exact ut
  have small := (divRight (show 0 < p by grind) (x:=1) (c:=1)).mpr (by grind)
  exact leMinCaps (Rat.mul_nonneg pa (by grind)) (Rat.mul_nonneg (by grind) (by grind))

theorem ratioRestore {s v : Rat} (hs : 0 < s) : s*(v/s)=v := by
  rw [Rat.mul_comm, Rat.div_mul_cancel (by grind)]

theorem priceRestore {s v : Rat} (hs : 0 < s) : s*v/s=v := by
  rw [Rat.div_def, Rat.mul_comm s v, Rat.mul_assoc, Rat.mul_inv_cancel _ (by grind), Rat.mul_one]

variable {V : Type} [Space V]
variable {G : Graph V} {P L W : V → Prop}
variable {r prev i : Nat} {u B x : Rat} {v : Row}
theorem toFrame (hr : 1760 ≤ r) (n : num V = (r:Int)*r+1)
    (frame : Frame G P (r:Int)) (bound : cap G (allV V) (r:Int))
    (tangent : Tangents G (r:Int))
    (st : Stop G P (r:Int) 1760 prev B v i u L)
    (cb : ∀ i, L i → rowDef G P r i ≤ v.a)
    (orig : actual G P L W r v)
    (small : (onS L (fun i => (r:Int)-size (sole G P i)):Rat)/(r:Rat) < B)
    (excess : ((size W-((v.n+i:Nat):Int)*(r:Int):Int):Rat)*(r:Rat)⁻¹ ≤ x) :
    let K := ((v.n+i:Nat):Int)
    let R := (r:Rat)⁻¹
    let p := 1/(1-v.w-v.p0)
    let A := min B (1-u+x)
    let eta := min (A*(p-1)) ((1-u)*(1-1/p))
    let H := load v (1/1760) 0 v.p0
    let Q := Qload H (1+x-u) A
    let total := v.mult*Q
    let width := v.mult*min (v.a*Q) (H.cap*A)
    let fee := fun M => refinePrice v M (1/1760) u (K:Rat) x eta A
    ∀ J β, fee 2 ≤ J → fee v.mult ≤ (v.mult-1)*β →
    ∃ (N : Nat) (w : V → Rat) (F : Graph (V × Fin N)) (ρ : Rat),
      RateFrame G P L W r K w F ρ R (1/1760) x eta v.mult total width J β := by
  intro K R p A eta H Q total width fee J β f2 fM
  obtain ⟨w,N,F,ρ,nN,scale,pw,cw,qw,dw,mono,capF,price,gap⟩ :=
    feedbackCopies hr n frame bound tangent st cb orig small excess
  obtain ⟨S,h,rem,place⟩ := orig
  obtain ⟨limit,lo⟩ := lowWindow hr n frame st rem place small x excess
  have rp : 0 < (r:Rat) := Rat.natCast_pos.mpr (by omega)
  have pr : 0 < R := Rat.inv_pos.mpr rp
  have hR := Rat.le_of_lt pr
  have Np : 0 < (num (Fin N):Rat) := Rat.intCast_pos.mpr nN
  have pos : 0 < ρ := by
    apply (Rat.mul_lt_mul_right Np).mp
    rw [Rat.zero_mul, Rat.mul_comm ρ,scale]
    exact pr
  have unit : ((r:Int):Rat)*R=1 := by
    rw [Rat.intCast_natCast]
    exact Rat.mul_inv_cancel _ (by grind)
  have nn (j : V) (li : L j) : 0 ≤ ((r:Int)-size (sole G P j):Int) :=
    Int.sub_nonneg.mpr (frame.limit j (st.sub j li))
  have pn : 0 ≤ deficit G P L (r:Int) w*R := by
    apply Rat.mul_nonneg _ hR
    exact qNonneg fun j lj => Rat.mul_nonneg (pw j lj) (Rat.intCast_nonneg.mpr (nn j lj))
  have pa : 0 ≤ A := by
    apply Rat.le_trans _ limit
    rw [Rat.div_def,←qCast]
    exact Rat.mul_nonneg (qNonneg fun j lj => Rat.intCast_nonneg.mpr (nn j lj)) hR
  obtain ⟨_,_,sp,su,_⟩ := rowGuards v st.row
  have plus : 0 ≤ eta := etaNN pa st.reserve.2 sp su
  have window : -eta ≤ ((size W-K*(r:Int):Int):Rat)*R := by
    have den : 0 ≤ 1/(r:Rat) := by rw [Rat.div_def,Rat.one_mul];exact hR
    exact Rat.le_trans (show -eta ≤ 1/(r:Rat)-eta by grind) lo
  obtain ⟨mult,_,_,_,v3,_⟩ := rowEndpoints v st.row st.checked
  have pm : 0 < v.mult := by grind
  have k : 1 ≤ K := by unfold K;omega
  refine ⟨N,w,F,ρ,frame,tangent,by omega,by have := st.count;unfold K; omega,k,price,
    nN,mono,capF,pw,cw,mult,pos,scale,unit,⟨hR,invAt1760 hr⟩,by decide +kernel,
    plus,⟨window,excess⟩,⟨pn,?_⟩,⟨qNonneg pw,?_⟩,?_,?_⟩
  · unfold width
    rw [priceRestore pm]
    exact dw
  · unfold total
    rw [priceRestore pm]
    exact qw
  · exact Rat.le_trans (gap 2 (by decide) mult) f2
  · exact Rat.le_trans (gap v.mult (by grind) Rat.le_refl) fM

end FixGraph.Front.Replacement
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.toFrame
