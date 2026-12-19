/- Derived from FeedbackCopies.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760RefineEstimate
import LowTry1760TightGraph
noncomputable section
open Classical Private617
namespace FixGraph.Front.Replacement
open FixGraph.Front.Inversion
set_option maxHeartbeats 6400000
set_option maxRecDepth 60000

variable {V : Type} [Space V]
variable {G : Graph V} {P L W : V → Prop}
variable {r prev i : Nat} {u B x : Rat} {v : Row}

/-- A measured upper bound x on the residual excess is sufficient.
Use the first window or its refined bound x₁, with the same W. -/
theorem feedbackCopies (hr : 1760 ≤ r) (n : num V = (r:Int)*r+1)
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
    ∃ (w : V → Rat) (N : Nat) (F : Graph (V × Fin N)) (ρ : Rat),
      0 < num (Fin N) ∧ (num (Fin N):Rat)*ρ=R ∧
      (∀ i, L i → 0 ≤ w i) ∧ (∀ i, L i → v.mult*w i ≤ 1) ∧
      rows L w ≤ Q ∧ deficit G P L (r:Int) w*R ≤ min (v.a*Q) (H.cap*A) ∧
      (∀ x y : V × Fin N, G.adj x.1 y.1 → F.adj x y) ∧
      cap F (fun z => W z.1) K ∧ subunion G P L W (r:Int) w F ∧
      ∀ M : Rat, 1 ≤ M → M ≤ v.mult →
        globalGap G F W (r:Int) K M ρ ≤ refinePrice v M (1/1760) u (K:Rat) x eta A := by
  intro K R p A eta H Q
  let d := ((size W-K*(r:Int):Int):Rat)*R
  obtain ⟨D,k,t,s⟩ := orig
  obtain ⟨fee,low⟩ := lowWindow hr n frame st t s small x excess
  have rp : 0 < (r:Rat) := Rat.natCast_pos.mpr (by omega)
  have pr : 0 ≤ R := Rat.le_of_lt (Rat.inv_pos.mpr rp)
  have l : -eta ≤ d := by
    have nn : 0 ≤ 1/(r:Rat) := by rw [Rat.div_def,Rat.one_mul]; exact pr
    apply Rat.le_trans _ low
    change -eta ≤ 1/(r:Rat)-eta
    grind
  have g : ZeroGuards v (1/1760) := zeroGuards st.row
  have m : copyWindow G P L W r v u A d :=
    tightGraph hr frame bound tangent st cb ⟨D,k,t,s⟩ fee Rat.le_refl
  obtain ⟨w,N,F,pos,pw,cw,qw,mw,extendsG,capF,cost⟩ := m
  let ρ := R/(num (Fin N):Rat)
  have hρ : (num (Fin N):Rat)*ρ=R := by
    rw [Rat.mul_comm]
    exact Rat.div_mul_cancel (by have := Rat.intCast_pos.mpr pos; grind)
  have count : K=(r:Int)-size L := by have := st.count; unfold K; omega
  have ck : 1 ≤ K := by
    have := (rowEndpoints v st.row st.checked).2.2.2.2.1
    unfold K
    omega
  have inc := loadMono g (show d ≤ x from excess) u A
  have upper := Rat.mul_le_mul_of_nonneg_left inc (Rat.le_of_lt g.pos)
  have mom : deficit G P L (r:Int) w*R ≤ min (v.a*Q) (H.cap*A) :=
    leMinCaps (Rat.le_trans (Rat.le_trans mw (minCaps _ _).1) upper)
      (Rat.le_trans mw (minCaps _ _).2)
  refine ⟨w,N,F,ρ,pos,hρ,pw,cw,Rat.le_trans qw inc,mom,extendsG,
    by rw [count]; exact capF,cost,?_⟩
  intro M large limit
  have caps (j : V) (lj : L j) : M*w j ≤ 1 :=
    Rat.le_trans (Rat.mul_le_mul_of_nonneg_right limit (pw j lj)) (cw j lj)
  have unit : ((r:Int):Rat)*R=1 := by
    rw [Rat.intCast_natCast]
    exact Rat.mul_inv_cancel _ (by grind)
  have pn : 0 ≤ deficit G P L (r:Int) w * R := by
    apply Rat.mul_nonneg _ pr
    apply qNonneg
    intro j lj
    exact Rat.mul_nonneg (pw j lj) (Rat.intCast_nonneg.mpr
      (Int.sub_nonneg.mpr (frame.limit j (st.sub j lj))))
  exact refinedBudget cost g (by omega) ck large caps hρ unit pr (invAt1760 hr)
    (d:=d) rfl l excess ⟨qNonneg pw,qw⟩ ⟨pn,mw⟩

end FixGraph.Front.Replacement
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.feedbackCopies
