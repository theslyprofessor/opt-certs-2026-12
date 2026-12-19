/- Derived from CountW.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760PrefixW

noncomputable section
open Classical Private617
namespace FixGraph.Front.Inversion
open FixGraph.Front.Replacement
set_option maxHeartbeats 3600000
set_option maxRecDepth 60000

variable {V : Type} [Space V]
variable {G : Graph V} {P L W : V → Prop} {r : Int}
variable {A : V → V → Prop} {k : V → Int} {w z : Rat}

private def side (G : Graph V) (P L W : V → Prop) (i x : V) :=
  (¬ L i ∧ sole G P i x) ∨ (L i ∧ demand G W i x)

private theorem rowCount (frame : Frame G P r) (t : Removed G P L W A k w z) (x : V) :
    onS P (fun i => I (side G P L W i x)) + I (held G P L x) = I (W x) := by
  let S := fun i => P i ∧ side G P L W i x
  rw [onI]
  change size S + I (held G P L x) = I (W x)
  have edge (i : V) (si : S i) : G.adj x i := si.2.elim (fun c => c.2.1) (fun d => d.2.2)
  have unique : size S ≤ 1 := by
    apply szLeOne
    intro i j a b
    rcases a.2 with c|d
    · exact (c.2.2 j b.1 (edge j b)).symm
    rcases b.2 with u|v
    · exact u.2.2 i a.1 (edge i a)
    · exact oneFromHeavy frame t.sub t.heavy x i j d.2.1 d.1 v.1 d.2.2 v.2.2
  have inside (i : V) (si : S i) : W x := by
    rcases si.2 with c|d
    · apply (t.exactW x).mpr
      rintro ⟨j,lj,q|q⟩
      · exact c.1 ((c.2.2 j (t.sub j lj) q.1) ▸ lj)
      · exact c.1 ((c.2.2 j (t.sub j lj) (t.assigned j x lj q).2.1) ▸ lj)
    · exact d.2.1
  have nn := sz S
  by_cases heldX : held G P L x
  · have wx : W x := by
      apply (t.exactW x).mpr
      rintro ⟨j,lj,q|q⟩
      · exact heldX.2 j lj q.1
      · exact heldX.2 j lj (t.assigned j x lj q).2.1
    have u : size S ≤ 0 := by
      apply Classical.byContradiction
      intro no
      obtain ⟨i,si⟩ := someP (P:=S) (by omega)
      rcases si.2 with c|d
      · exact notSole heldX.1 i c.2
      · exact heldX.2 i d.1 d.2.2
    rw [pos heldX,pos wx]
    omega
  rw [neg heldX]
  by_cases wx : W x
  · have found : ∃ i, S i := by
      by_cases light : ∃ i, L i ∧ G.adj x i
      · obtain ⟨i,l,e⟩ := light
        exact ⟨i,t.sub i l,Or.inr ⟨l,wx,e⟩⟩
      obtain ⟨i,p,n,e⟩ := t.heavy x wx
      have d : deg G P x = 1 := (frame.cover12 x).resolve_right
        (fun u => heldX ⟨u,fun j lj a => light ⟨j,lj,a⟩⟩)
      refine ⟨i,p,Or.inl ⟨n,e,?_⟩⟩
      intro j pj a
      apply Classical.byContradiction
      intro ne
      have b := size2 (P:=fun v => P v ∧ G.adj x v) ⟨pj,a⟩ ⟨p,e⟩ ne
      rw [degSize] at d
      omega
    obtain ⟨i,s⟩ := found
    have lower : 1 ≤ size S := by
      rw [←sing i]
      exact sizeMono (P:=fun j => j=i) (fun j e => e.symm ▸ s)
    rw [pos wx]
    omega
  · rw [neg wx]
    have u : size S ≤ 0 := by
      apply Classical.byContradiction
      intro no
      obtain ⟨i,si⟩ := someP (P:=S) (by omega)
      exact wx (inside i si)
    omega

/-- Exact account before relaxing either the internal-double count or
the total number of doubles. Valid even when the assigned rows are empty. -/
theorem exactW (frame : Frame G P r) (t : Removed G P L W A k w z) :
    onS L (fun i => r-size (sole G P i)+size (demand G W i)) + size (held G P L) + 1 =
      size W - (r-size L)*r + size (fun x => deg G P x = 2) := by
  let H := fun i => P i ∧ ¬L i
  have splitP (i : V) : I (P i) = I (H i) + I (L i) := by
    by_cases li : L i
    · simp [H,I,li,t.sub i li]
    · simp [H,I,li]
  have count : size H = r-size L := by
    have c := cutSize splitP
    have e := frame.order
    omega
  have a : onS H (fun i => size (side G P L W i)) = onS H (fun i => size (sole G P i)) := by
    apply onEq
    intro i hi
    apply szEq
    intro x
    simp [side,hi.2]
  have b : onS L (fun i => size (side G P L W i)) = onS L (fun i => size (demand G W i)) := by
    apply onEq
    intro i li
    apply szEq
    intro x
    simp [side,li]
  have h := eq (rowCount frame t)
  rw [add,←onSum P (fun i x => I (side G P L W i x))] at h
  change onS P (fun i => size (side G P L W i)) + size (held G P L) = size W at h
  rw [cut splitP,a,b] at h
  have p := frame.account
  rw [cut splitP,onSub H,onConst,count] at p
  rw [onAdd]
  omega

private theorem countScaled {s b y : Int} {r u : Rat} (rp : 0 < r)
    (bound : (s:Rat) + (b:Rat) ≤ (y:Rat)+r)
    (reserve : u*r ≤ (b:Rat)) :
    (s:Rat)/r ≤ 1+(y:Rat)*r⁻¹-u := by
  rw [←Rat.div_def]
  have a : (s:Rat)/r*r=(s:Rat) := Rat.div_mul_cancel (by grind)
  have c : (y:Rat)/r*r=(y:Rat) := Rat.div_mul_cancel (by grind)
  apply Classical.byContradiction
  intro bad
  have f := (Rat.mul_lt_mul_right (c:=r) rp).mpr
    (show 1+(y:Rat)/r-u < (s:Rat)/r by grind)
  grind

theorem sumBound {r R prev j : Nat} {u tail : Rat} {v : Row}
    (hr : R ≤ r) (frame : Frame G P (r:Int))
    (st : Stop G P (r:Int) R prev tail v j u L)
    (t : Removed G P L W A k w z) :
    let K := ((v.n+j:Nat):Int)
    let d := ((size W-K*(r:Int):Int):Rat)*(r:Rat)⁻¹
    (onS L (fun i => (r:Int)-size (sole G P i)+size (demand G W i)):Rat)/(r:Rat) ≤ 1+d-u := by
  intro K d
  have rp : 0 < (r:Rat) := Rat.natCast_pos.mpr (by have := st.limit; omega)
  have numK : (r:Int)-size L = K := by unfold K; have := st.count; omega
  have q := exactW frame t
  rw [numK] at q
  have whole : onS L (fun i => (r:Int)-size (sole G P i)+size (demand G W i))
      + size (held G P L) ≤ size W-K*(r:Int)+(r:Int) := by have := frame.few; omega
  have bound := Rat.intCast_le_intCast.mpr whole
  rw [Rat.intCast_add,Rat.intCast_add,Rat.intCast_natCast] at bound
  have paid := st.paid
  rw [Rat.intCast_natCast] at paid
  exact countScaled rp bound paid

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.exactW
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.sumBound
