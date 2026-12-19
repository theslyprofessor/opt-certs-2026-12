/- Derived from StopW.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760SparseW

noncomputable section
open Classical Private617
namespace FixGraph.Front.Inversion
set_option maxHeartbeats 3600000
set_option maxRecDepth 60000
variable {V : Type} [Space V]
variable {G : Graph V} {P L W : V → Prop} {r : Int} {i : V}

/-- Exact floor. k is a count, D is the unnormalized deficit. -/
structure Places (D k : Int) (s : Rat) : Prop where
  lo : 0 ≤ k
  fits : (k:Rat)*s ≤ (D:Rat)
  full : (D:Rat) < ((k:Rat)+1)*s

theorem places {D : Int} {a w p e : Rat} (hr : 0 < (r:Rat))
    (er : 1 ≤ e*(r:Rat)) (nd : 0 ≤ D) (cb : (D:Rat) ≤ a*(r:Rat))
    (s : 0 < 1-w-p) (pw : 0 ≤ w) (sp : a < 2*(p-e)*(1-w-p)) :
    ∃ k, Places D k (1-w-p) := by
  have rp := Rat.intCast_pos.mp hr
  obtain ⟨k,lo,_,fits,c⟩ := lastFits _ (1-w-p) (Rat.intCast_nonneg.mpr nd)
    (N:=2*r) (by omega)
  refine ⟨k,lo,fits,?_⟩
  rcases c with h|h
  · rw [h,Rat.intCast_mul,Rat.intCast_ofNat]
    have u := (Rat.mul_lt_mul_right (c:=(r:Rat)) hr).mpr sp
    have v := Rat.mul_le_mul_of_nonneg_right (show p ≤ 1 by grind) (Rat.le_of_lt hr)
    have g : 2*(p-e)*(r:Rat) ≤ 2*(r:Rat)+1 := by grind
    have f := Rat.mul_le_mul_of_nonneg_right g (Rat.le_of_lt s)
    grind
  · exact h

theorem Places.upper {D k n : Int} {s : Rat} (t : Places D k s) (hs : 0 < s)
    (u : (n:Rat)*s ≤ (D:Rat)) : n ≤ k := by
  have h := t.full
  have p : (n:Rat) < (k:Rat)+1 := by
    apply (Rat.mul_lt_mul_right (c:=s) hs).mp
    grind
  have b : n < k+1 := Rat.intCast_lt_intCast.mp (by
    rw [Rat.intCast_add,Rat.intCast_ofNat];exact p)
  omega

theorem Places.lower {D k : Int} {s : Rat} (t : Places D k s) (hs : s ≤ 1) : D ≤ k := by
  have u := t.full
  have q := Rat.intCast_nonneg.mpr t.lo
  have g := Rat.mul_le_mul_of_nonneg_left hs (show 0 ≤ (k:Rat)+1 by grind)
  have p : (D:Rat) < (k:Rat)+1 := by grind
  have b : D < k+1 := Rat.intCast_lt_intCast.mp (by
    rw [Rat.intCast_add,Rat.intCast_ofNat];exact p)
  omega

theorem twiceShort (h : Frame G P r) (capG : cap G (allV V) r)
    (subL : ∀ i, L i → P i) (hr : 0 < (r:Rat))
    {w a e : Rat} (er : 1 ≤ e*(r:Rat)) (nw : 0 < w)
    (guard : a*a+e < w*w)
    (cb : ∀ i, L i → ((r-size (sole G P i):Int):Rat) ≤ a*(r:Rat))
    (x : V) (t : twice G L x) :
    ∃ i, L i ∧ G.adj x i ∧ (width G P i x : Rat) ≤ w*(r:Rat) := by
  obtain ⟨i,j,li,lj,n,ei,ej⟩ := t
  have pi := subL i li
  have pj := subL j lj
  let A := sole G P i
  let B := sole G P j
  let D := r-size A
  let F := r-size B
  have c := (joins h (h.rows i pi) (h.rows j pj) (apartRows pi n)).1
  have v := rectangle (A:=A) (B:=B) (fun _ p => p.1) (fun _ p => p.1)
      (joinMisses h capG pi pj n (twoNeighbours h pi pj n ei ej))
  have d : 0 ≤ D := Int.sub_nonneg.mpr (h.limit i pi)
  have f : 0 ≤ F := Int.sub_nonneg.mpr (h.limit j pj)
  have rect : width G P i x * width G P j x ≤ r+D*F := by
    apply Int.le_trans v
    change onS A (deg G B) ≤ (r-1)+(D-1)*(F-1) at c
    grind
  have rct := Rat.intCast_le_intCast.mpr rect
  rw [Rat.intCast_mul,Rat.intCast_add,Rat.intCast_mul] at rct
  have nr := Rat.le_of_lt hr
  have l : (D:Rat) ≤ a*(r:Rat) := cb i li
  have u : (F:Rat) ≤ a*(r:Rat) := cb j lj
  have l1 := Rat.mul_le_mul_of_nonneg_right l (Rat.intCast_nonneg.mpr f)
  have l2 := Rat.mul_le_mul_of_nonneg_left u (Rat.le_trans (Rat.intCast_nonneg.mpr d) l)
  have l3 := Rat.mul_le_mul_of_nonneg_right er nr
  have l4 := (Rat.mul_lt_mul_right (c:=(r:Rat)) hr).mpr
    ((Rat.mul_lt_mul_right (c:=(r:Rat)) hr).mpr guard)
  by_cases sm : (width G P i x : Rat) ≤ w*(r:Rat)
  · exact ⟨i,li,ei,sm⟩
  refine ⟨j,lj,ej,?_⟩
  apply Classical.byContradiction
  intro no
  have l5 := Rat.mul_le_mul_of_nonneg_right (show w*(r:Rat) ≤ (width G P i x : Rat) by grind)
    (Rat.intCast_nonneg.mpr (show 0 ≤ width G P j x from sz _))
  have l6 := Rat.mul_le_mul_of_nonneg_left (show w*(r:Rat) ≤ (width G P j x : Rat) by grind)
    (Rat.mul_nonneg (Rat.le_of_lt nw) nr)
  grind

/-- Guards extracted from the existing arithmetic row, without assuming
a numerical schedule at the actual value of r. -/
theorem rowGuards (v : Row) {R prev : Nat} {tail : Rat} (ok : rowOK v R prev tail = true) :
    let e := 1/(R:Rat)
    0 < v.w ∧ v.w < v.V ∧ 0 < 1-v.w-v.p0 ∧ 1-v.w-v.p0 ≤ 1 ∧
    v.a*v.a + e < v.w*v.w ∧ v.a < 2*(v.p0-e)*(1-v.w-v.p0) := by
  simp only [rowOK,Bool.and_eq_true,decide_eq_true_eq,sparse] at ok
  have g := ok.1.1.1.1
  have p := ok.1.1.1.2
  obtain ⟨_,_,_,_,_,_,_,_,_,nr,_,_,_,_,_,_,_,w,l,y,_,_,_,_,_,_,_,
          a,b,c,d,z,sqr,_⟩ := g
  clear ok
  have nr' : 0 < R := by omega
  have ep : 0 ≤ 1/(R:Rat) := by
    rw [Rat.div_def,Rat.one_mul]
    exact Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr nr'))
  unfold sq at sqr
  exact ⟨w,by grind,by grind,by grind,sqr,p⟩

theorem stopW {r R prev j : Nat} {u tail : Rat} {v : Row}
    (hr : R ≤ r) (h : Frame G P (r:Int)) (capG : cap G (allV V) (r:Int))
    (st : Stop G P (r:Int) R prev tail v j u L)
    (cb : ∀ i, L i → (((r:Int)-size (sole G P i):Int):Rat)/(r:Rat) ≤ v.a) :
    ∃ W A k, Removed G P L W A k (v.w*(r:Rat)) (v.V*(r:Rat)) ∧
      ∀ i, L i → Places ((r:Int)-size (sole G P i)) (k i) (1-v.w-v.p0) := by
  obtain ⟨w,top,pos,_,sqr,pad⟩ := rowGuards v st.row
  have rp : 0 < R := by have := st.limit; omega
  have nr := Rat.natCast_pos.mpr rp
  have ru : 0 < (r:Rat) := Rat.natCast_pos.mpr (by omega)
  have hi := Rat.natCast_le_natCast.mpr hr
  have e : 1 ≤ 1/(R:Rat)*(r:Rat) := by
    have f : 0 ≤ 1/(R:Rat) := by rw [Rat.div_def,Rat.one_mul]; exact Rat.le_of_lt (Rat.inv_pos.mpr nr)
    have g := Rat.mul_le_mul_of_nonneg_left hi f
    rw [Rat.div_mul_cancel (show (R:Rat) ≠ 0 by grind)] at g
    exact g
  have cost (i : V) (l : L i) : (((r:Int)-size (sole G P i):Int):Rat) ≤ v.a*(r:Rat) := by
    have v1 := cb i l
    have g := Rat.mul_le_mul_of_nonneg_right v1 (Rat.le_of_lt ru)
    rw [Rat.div_mul_cancel (show (r:Rat) ≠ 0 by grind)] at g
    exact g
  have ri : 0 < ((r:Int):Rat) := by rw [Rat.intCast_natCast]; exact ru
  have ei : 1 ≤ 1/(R:Rat)*((r:Int):Rat) := by rw [Rat.intCast_natCast]; exact e
  have ci (i : V) (l : L i) : (((r:Int)-size (sole G P i):Int):Rat) ≤ v.a*((r:Int):Rat) := by
    rw [Rat.intCast_natCast]; exact cost i l
  have slots (i : V) : ∃ k : Int, 0 ≤ k ∧
      (L i → Places ((r:Int)-size (sole G P i)) k (1-v.w-v.p0)) := by
    by_cases l : L i
    · obtain ⟨k,t⟩ := places ri ei (Int.sub_nonneg.mpr (h.limit i (st.sub i l))) (ci i l)
        pos (Rat.le_of_lt w) pad
      exact ⟨k,t.lo,fun _ => t⟩
    · exact ⟨0,by omega,fun a => False.elim (l a)⟩
  let k := fun i => choose (slots i)
  have low (i : V) : 0 ≤ k i := (choose_spec (slots i)).1
  have pl (i : V) (l : L i) : Places ((r:Int)-size (sole G P i)) (k i) (1-v.w-v.p0) :=
    (choose_spec (slots i)).2 l
  have short := twiceShort h capG st.sub ri ei w sqr ci
  simp only [Rat.intCast_natCast] at short
  have room (i : V) (l : L i) : size (closeTo G P i (v.w*(r:Rat))) ≤ k i := by
    have f := closeBound h (st.sub i l) ri ei (ci i l) pos pad
    rw [Rat.intCast_natCast] at f
    exact (pl i l).upper pos f
  have wz := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt top) (Rat.le_of_lt ru)
  obtain ⟨W,A,t⟩ := constructW h st.sub k low wz short room
  exact ⟨W,A,k,t,pl⟩

end FixGraph.Front.Inversion

set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.stopW
