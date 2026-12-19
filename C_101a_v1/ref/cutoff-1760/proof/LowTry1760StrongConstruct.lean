/- Derived from StrongConstruct.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760StopW

/-! Keep the short support choice of every light-light double.
    The construction and floor argument follow ConstructW and StopW.
    These declarations leave the previously checked theorems unchanged. -/
noncomputable section
open Classical Private617
namespace FixGraph.Front.Inversion
open FixGraph.Front.Replacement
set_option maxHeartbeats 3600000
set_option maxRecDepth 60000

variable {V : Type} [Space V]
variable {G : Graph V} {P L W : V → Prop} {r : Int}

/-- The projection toRemoved recovers the original contract. -/
structure StrongRemoved (G : Graph V) (P L W : V → Prop) (A : V → V → Prop)
    (k : V → Int) (w z : Rat) : Prop extends Removed G P L W A k w z where
  shortBoth : ∀ i x, L i → A i x → twice G L x → (width G P i x : Rat) ≤ w

theorem strongConstructW (frame : Frame G P r) (subL : ∀ i, L i → P i)
    (k : V → Int) (nonnegK : ∀ i, 0 ≤ k i)
    {w z : Rat} (wz : w ≤ z)
    (short : ∀ x, twice G L x → ∃ i, L i ∧ G.adj x i ∧ (width G P i x : Rat) ≤ w)
    (room : ∀ i, L i → size (closeTo G P i w) ≤ k i) :
    ∃ W A, StrongRemoved G P L W A k w z := by
  have pick (x : V) : ∃ i, twice G L x → L i ∧ G.adj x i ∧ (width G P i x : Rat) ≤ w := by
    by_cases d : twice G L x
    · obtain ⟨i,a⟩ := short x d
      exact ⟨i,fun _ => a⟩
    · exact ⟨x,fun e => False.elim (d e)⟩
  let f := fun x => choose (pick x)
  have owner (x : V) (d : twice G L x) :
      L (f x) ∧ G.adj x (f x) ∧ (width G P (f x) x : Rat) ≤ w :=
    choose_spec (pick x) d
  let S := eligible G P L f z
  let A := fun i => choose (trimRank (S i) (width G P i) (k i) (nonnegK i))
  have sel (i : V) : Trimmed (S i) (A i) (width G P i) (k i) :=
    choose_spec (trimRank (S i) (width G P i) (k i) (nonnegK i))
  have kept (i x : V) (li : L i) (s : S i x) (u : (width G P i x : Rat) ≤ w) : A i x := by
    apply noShortLoss (sel i) (z:=width G P i x) _ s (Int.le_refl _)
    apply Int.le_trans _ (room i li)
    apply sizeMono
    intro y p
    exact ⟨notSole p.1.1 i,Rat.le_trans (Rat.intCast_le_intCast.mpr p.2) u⟩
  let W := fun x => ¬∃ i, L i ∧ (sole G P i x ∨ A i x)
  have heavy : HasHeavy G P L W := by
    intro x wx
    apply Classical.byContradiction
    intro no
    have allL (i : V) (pi : P i) (e : G.adj x i) : L i :=
      Classical.byContradiction fun n => no ⟨i,pi,n,e⟩
    have d := frame.cover12 x
    have good : 0 < deg G P x := by omega
    rw [degSize] at good
    obtain ⟨i,pi,e⟩ := someP good
    have li := allL i pi e
    have t : ∃ j, P j ∧ G.adj x j ∧ i ≠ j := by
      apply Classical.byContradiction
      intro bad
      exact wx ⟨i,li,Or.inl ⟨e,fun j p u => Classical.byContradiction fun n =>
        bad ⟨j,p,u,Ne.symm n⟩⟩⟩
    obtain ⟨j,pj,g,ne⟩ := t
    have b := size2 (P:=fun v => P v ∧ G.adj x v) ⟨pi,e⟩ ⟨pj,g⟩ ne
    have two : deg G P x = 2 := by rw [degSize] at d ⊢; omega
    obtain ⟨l,a,u⟩ := owner x ⟨i,j,li,allL j pj g,ne,e,g⟩
    exact wx ⟨f x,l,Or.inr (kept _ _ l ⟨two,a,fun _ => rfl,Rat.le_trans u wz⟩ u)⟩
  have avail (i x : V) (li : L i) (wx : W x) (e : G.adj x i)
      (u : (width G P i x : Rat) ≤ z) : S i x := by
    have n := lightDemands frame subL heavy li wx e
    refine ⟨n.1,e,?_,u⟩
    rintro ⟨j,l,p,q,ne,a,b⟩
    exact False.elim (ne (oneFromHeavy frame subL heavy x j l wx p q a b))
  have out (i x : V) (li : L i) (wx : W x) : ¬A i x :=
    fun a => wx ⟨i,li,Or.inr a⟩
  have shortBoth (i x : V) (_ : L i) (a : A i x) (d : twice G L x) :
      (width G P i x : Rat) ≤ w := by
    have s := (sel i).sub x a
    have hb := (owner x d).2.2
    rw [s.2.2.1 d] at hb
    exact hb
  refine ⟨W,A,⟨subL,fun _ => Iff.rfl,heavy,?_,?_,fun i _ => (sel i).limit,?_,?_⟩,shortBoth⟩
  · intro i x _ a
    have s := (sel i).sub x a
    exact ⟨s.1,s.2.1,s.2.2.2⟩
  · intro i j x p q a b
    by_cases e : i=j
    · exact e
    have u := (sel i).sub x a
    have v := (sel j).sub x b
    have d : twice G L x := ⟨i,j,p,q,e,u.2.1,v.2.1⟩
    exact (u.2.2.1 d).symm.trans (v.2.2.1 d)
  · intro i x li wx e
    have no : ¬ (width G P i x : Rat) ≤ w :=
      fun a => out i x li wx (kept i x li (avail i x li wx e (Rat.le_trans a wz)) a)
    grind
  · intro i x li wx e u
    exact (sel i).order x (avail i x li wx e u) (out i x li wx)

theorem strongStopW {r R prev j : Nat} {u tail : Rat} {v : Row}
    (hr : R ≤ r) (h : Frame G P (r:Int)) (capG : cap G (allV V) (r:Int))
    (st : Stop G P (r:Int) R prev tail v j u L)
    (cb : ∀ i, L i → (((r:Int)-size (sole G P i):Int):Rat)/(r:Rat) ≤ v.a) :
    ∃ W A k, StrongRemoved G P L W A k (v.w*(r:Rat)) (v.V*(r:Rat)) ∧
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
  obtain ⟨W,A,t⟩ := strongConstructW h st.sub k low wz short room
  exact ⟨W,A,k,t,pl⟩

end FixGraph.Front.Inversion
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.strongConstructW
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.strongStopW
