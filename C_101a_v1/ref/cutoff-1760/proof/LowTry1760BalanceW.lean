/- Derived from BalanceW.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760CountRows

noncomputable section
open Classical Private617
namespace FixGraph.Front.Inversion
open FixGraph.Front.Replacement
set_option maxHeartbeats 3600000
set_option maxRecDepth 60000

variable {V : Type} [Space V]
variable {G : Graph V} {P L W : V → Prop} {r : Int}
variable {A : V → V → Prop} {k : V → Int} {w z : Rat}

/-- A decomposition independent of the heavy-side count. -/
theorem Removed.partition (t : Removed G P L W A k w z) :
    size W + onS L (fun i => size (sole G P i)) + onS L (fun i => size (A i)) = num V := by
  let B := fun (i x : V) => sole G P i x ∨ A i x
  have unique (x : V) : size (fun i => L i ∧ B i x) ≤ 1 := by
    apply szLeOne
    rintro i j ⟨li,p|p⟩ ⟨lj,q|q⟩
    · exact q.2 i (t.sub i li) p.1
    · exact False.elim (notSole (t.assigned j x lj q).1 i p)
    · exact False.elim (notSole (t.assigned i x li p).1 j q)
    · exact t.unique i j x li lj p q
  have point (x : V) : I (W x) + onS L (fun i => I (B i x)) = 1 := by
    rw [onI]
    by_cases wx : W x
    · have zero : size (fun i => L i ∧ B i x) = 0 := by
        have n := sz (fun i => L i ∧ B i x)
        apply Classical.byContradiction
        intro ne
        exact (t.exactW x).mp wx (someP (P:=fun i => L i ∧ B i x) (by omega))
      rw [pos wx,zero,Int.add_zero]
    · have y : ∃ i, L i ∧ B i x :=
        Classical.byContradiction fun no => wx ((t.exactW x).mpr no)
      obtain ⟨i,p⟩ := y
      have l : 1 ≤ size (fun j => L j ∧ B j x) := by
        rw [←sing i]
        exact sizeMono (P:=fun j => j=i) (fun j e => e.symm ▸ p)
      have u := unique x
      rw [neg wx]
      omega
  have split : onS L (fun i => size (B i)) = onS L (fun i => size (sole G P i)+size (A i)) := by
    apply onEq
    intro i l
    exact cutSize (unionCut (fun x p q => notSole (t.assigned i x l q).1 i p))
  have s := eq point
  rw [add,←onSum L (fun i x => I (B i x)),const,Int.mul_one] at s
  change size W + onS L (fun i => size (B i)) = num V at s
  rw [split,onAdd] at s
  omega

theorem Removed.delta (t : Removed G P L W A k w z) (n : num V = r*r+1) :
    size W-(r-size L)*r = 1 + onS L (fun i => r-size (sole G P i)) -
      onS L (fun i => size (A i)) := by
  have h := t.partition
  rw [n] at h
  rw [onSub,onConst]
  grind

private theorem minUp {a x y : Rat} (l : a ≤ x) (r : a ≤ y) : a ≤ min x y := by
  change a ≤ if x≤y then x else y
  split <;> assumption

private theorem cancel {x y t : Rat} (ht : 0 < t) (u : x*t ≤ y*t) : x ≤ y := by
  apply Classical.byContradiction
  intro no
  have := (Rat.mul_lt_mul_right (c:=t) ht).mpr (show y < x by grind)
  grind

/-- d has the stronger lower bound ρ−η. X is unnormalized excess,
S is the count of private deficits and B the count of assigned doubles. -/
private theorem residualEta {X S B r s u tail x : Rat}
    (rp : 0 < r) (sp : 0 < s) (su : s ≤ 1)
    (eqn : X=1+S-B) (card : S+1+u*r ≤ X+r) (slots : B*s ≤ S)
    (small : S/r < tail) (upper : X*r⁻¹ ≤ x) :
    let P := 1/s
    let a := min tail (1-u+x)
    let eta := min (a*(P-1)) ((1-u)*(1-1/P))
    S/r ≤ a ∧ 1/r-eta ≤ X*r⁻¹ := by
  intro P a eta
  have pc : P*s=1 := Rat.div_mul_cancel (by grind)
  have pg : 1 ≤ P := cancel sp (by grind)
  have inv : 1/P=s := by
    have t : 1/P*P=1 := Rat.div_mul_cancel (by grind)
    have l : 1/P ≤ s := cancel (show 0<P by grind) (by grind)
    have h : s ≤ 1/P := cancel (show 0<P by grind) (by grind)
    grind
  have rc : 1/r*r=1 := Rat.div_mul_cancel (by grind)
  have xc : X*r⁻¹*r=X := by rw [←Rat.div_def]; exact Rat.div_mul_cancel (by grind)
  have sc : S/r*r=S := Rat.div_mul_cancel (by grind)
  have a0 : S/r ≤ a := by
    apply minUp (Rat.le_of_lt small)
    have b := Rat.mul_le_mul_of_nonneg_right upper (Rat.le_of_lt rp)
    apply cancel rp
    grind
  refine ⟨a0,?_⟩
  have one : 1/r-X*r⁻¹ ≤ a*(P-1) := by
    have b : B ≤ S*P := by
      apply cancel sp
      rw [Rat.mul_assoc,pc,Rat.mul_one]
      exact slots
    have l := Rat.mul_le_mul_of_nonneg_right a0 (show 0 ≤ P-1 by grind)
    have m := Rat.mul_le_mul_of_nonneg_right l (Rat.le_of_lt rp)
    have s1 : S/r*(P-1)*r = S*(P-1) := by
      rw [Rat.mul_assoc,Rat.mul_comm (P-1),←Rat.mul_assoc,sc]
    rw [s1] at m
    apply cancel rp
    grind
  have two : 1/r-X*r⁻¹ ≤ (1-u)*(1-1/P) := by
    rw [inv]
    have b : B ≤ (1-u)*r := by grind
    have l := Rat.mul_le_mul_of_nonneg_right b (show 0 ≤ 1-s by grind)
    apply cancel rp
    grind
  have b : 1/r-X*r⁻¹ ≤ eta := minUp one two
  grind

/-- Works at the original x and again after any justified feedback pass.
The same W and the same assignments are used throughout. -/
theorem lowWindow {r R prev j : Nat} {u tail : Rat} {v : Row}
    (hr : R ≤ r) (n : num V = (r:Int)*r+1) (frame : Frame G P (r:Int))
    (st : Stop G P (r:Int) R prev tail v j u L)
    (t : Removed G P L W A k (v.w*(r:Rat)) (v.V*(r:Rat)))
    (places : ∀ i, L i → Places ((r:Int)-size (sole G P i)) (k i) (1-v.w-v.p0))
    (small : (onS L (fun i => (r:Int)-size (sole G P i)):Rat)/(r:Rat) < tail) :
    let K := ((v.n+j:Nat):Int)
    let d := ((size W-K*(r:Int):Int):Rat)*(r:Rat)⁻¹
    ∀ x : Rat, d ≤ x →
    let p := 1/(1-v.w-v.p0)
    let a := min tail (1-u+x)
    let eta := min (a*(p-1)) ((1-u)*(1-1/p))
    (onS L (fun i => (r:Int)-size (sole G P i)):Rat)/(r:Rat) ≤ a ∧ 1/(r:Rat)-eta ≤ d := by
  intro K d x upper
  let s := 1-v.w-v.p0
  let X := size W-K*(r:Int)
  let S := onS L (fun i => (r:Int)-size (sole G P i))
  let B := onS L (fun i => size (A i))
  let H := size (held G P L)
  have rp : 0 < (r:Rat) := Rat.natCast_pos.mpr (by have := st.limit; omega)
  have sp : 0 < s := (rowGuards v st.row).2.2.1
  have su : s ≤ 1 := (rowGuards v st.row).2.2.2.1
  have hk : (r:Int)-size L = K := by unfold K; have := st.count; omega
  have delta : X = 1+S-B := by
    have h := t.delta n
    rw [hk] at h
    exact h
  have eqn : (X:Rat) = 1+(S:Rat)-(B:Rat) := by
    rw [delta,Rat.intCast_sub,Rat.intCast_add,Rat.intCast_ofNat]
  have card : (S:Rat)+1+u*(r:Rat) ≤ (X:Rat)+(r:Rat) := by
    have h := exactW frame t
    rw [hk,onAdd] at h
    have m : 0 ≤ onS L (fun i => size (demand G W i)) :=
      nonneg fun i => Int.mul_nonneg (nn _) (sz _)
    have q : S+1+H ≤ X+(r:Int) := by
      have := frame.few
      unfold S H X
      omega
    have l := Rat.intCast_le_intCast.mpr q
    simp only [Rat.intCast_add,Rat.intCast_ofNat,Rat.intCast_natCast] at l
    have c : u*(r:Rat) ≤ (H:Rat) := by
      have u1 := st.paid
      rw [Rat.intCast_natCast] at u1
      exact u1
    grind
  have slots : (B:Rat)*s ≤ (S:Rat) := by
    unfold B S
    rw [←qCast,←qCast,←qRight]
    apply qMono
    intro i li
    have low := Rat.intCast_le_intCast.mpr (t.limit i li)
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right low (Rat.le_of_lt sp)) (places i li).fits
  exact residualEta rp sp su eqn card slots small upper

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.Removed.delta
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.lowWindow
