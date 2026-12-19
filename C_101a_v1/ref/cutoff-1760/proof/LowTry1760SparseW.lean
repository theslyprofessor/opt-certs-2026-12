/- Derived from SparseW.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760ConstructW

noncomputable section
open Classical Private617
namespace FixGraph.Front.Inversion
set_option maxHeartbeats 3600000
set_option maxRecDepth 60000

variable {V : Type} [Space V]
variable {G : Graph V} {P A B : V → Prop} {r : Int} {i : V}

/-- Diagonals are compulsory, giving the crucial linear improvement in (3). -/
theorem sharpDebt (G : Graph V) (B : V → Prop) :
    debt G B ≤ size B * size B - size B := by
  have h : onS B (fun _ => 1) ≤ vol G B := by
    apply onMono
    intro x bx
    rw [degSize]
    have c := sing x
    rw [←c]
    apply mono
    intro y
    by_cases e : y=x
    · subst y
      rw [pos (show x=x from rfl),pos (show B x ∧ G.adj x x from ⟨bx,G.refl x⟩)]
      exact Int.le_refl _
    · rw [neg e]
      exact nn _
  rw [onConst,Int.mul_one] at h
  unfold debt
  omega

theorem sharpQuota (h : Frame G P r) (q : clique G A)
    (dis : ∀ x, A x → B x → False) {t k : Int}
    (u : ∀ x, B x → size (misses G A x) ≤ t)
    (lo : 0 ≤ k) (hi : k ≤ size B) :
    2*(r-1)*(k-(r-size A)) ≤ 2*t*k+k*k-k := by
  obtain ⟨T,subT,s⟩ := trimSet lo hi
  have c : ∀ v, I (A v ∨ T v) = I (A v) + I (T v) :=
    unionCut fun x p a => dis x p (subT x a)
  have l := debtLow h (fun v => A v ∨ T v)
  have w : onS T (fun x => size (misses G A x)) ≤ onS T (fun _ => t) :=
    onMono fun x a => u x (subT x a)
  have z : debt G A = 0 := by rw [debt,cliqueVol q,Int.sub_self]
  rw [cutSize c,debtCut c,z] at l
  rw [onConst] at w
  have d := sharpDebt G T
  rw [←s]
  grind

/-- Largest feasible integer up to a given cap, by recursion. -/
theorem lastFits (d s : Rat) (nn : 0 ≤ d) {N : Int} (lo : 0 ≤ N) :
    ∃ k : Int, 0 ≤ k ∧ k ≤ N ∧ (k:Rat)*s ≤ d ∧ (k=N ∨ d < ((k:Rat)+1)*s) := by
  suffices h : ∀ n : Nat, ∃ k : Int, 0 ≤ k ∧ k ≤ (n:Int) ∧ (k:Rat)*s ≤ d ∧
      (k=(n:Int) ∨ d < ((k:Rat)+1)*s) by
    have u := h N.toNat
    rw [show (N.toNat:Int) = N by omega] at u
    exact u
  intro n
  induction n with
  | zero =>
    refine ⟨0,by omega,by omega,?_,Or.inl (by omega)⟩
    simpa using nn
  | succ n ih =>
    by_cases h : (((n.succ:Int):Rat))*s ≤ d
    · exact ⟨(n.succ:Int),by omega,by omega,h,Or.inl rfl⟩
    obtain ⟨k,a,b,l,e⟩ := ih
    refine ⟨k,a,by omega,l,Or.inr ?_⟩
    rcases e with e|e
    · rw [show (n.succ:Int) = k+1 by omega,Rat.intCast_add,Rat.intCast_ofNat] at h
      grind
    · exact e

private theorem sparseCut {R a d p z e n t : Rat}
    (hr : 0 < R) (er : 1 ≤ e*R)
    (nd : 0 ≤ d) (cb : d ≤ a*R) (s : 0 < 1-z-p)
    (sp : a < 2*(p-e)*(1-z-p))
    (nn : 0 ≤ n) (tmax : t ≤ z*R)
    (prev : (n-1)*(1-z-p) ≤ d)
    (first : d < n*(1-z-p))
    (q : 2*(R-1)*(n-d) ≤ 2*t*n+n*n-n) : False := by
  have pad := (Rat.mul_lt_mul_right (c:=R) hr).mpr sp
  have small : n-1 < 2*(p-e)*R := by
    apply (Rat.mul_lt_mul_right (c:=1-z-p) s).mp
    grind
  have bound : n+1 ≤ 2*p*R := by grind
  have c := Rat.mul_le_mul_of_nonneg_right bound nn
  have lim := Rat.mul_le_mul_of_nonneg_right tmax nn
  have contra := (Rat.mul_lt_mul_right (c:=R) hr).mpr first
  grind

/-- Sparse quota bound on every actual light row, usable at any of the
certified pads, including chords. z is normalized by r. -/
theorem closeBound (h : Frame G P r) (pi : P i) {z p a e : Rat}
    (hr : 0 < (r:Rat)) (er : 1 ≤ e*(r:Rat))
    (cb : ((r-size (sole G P i):Int):Rat) ≤ a*(r:Rat))
    (s : 0 < 1-z-p) (sp : a < 2*(p-e)*(1-z-p)) :
    (size (closeTo G P i (z*(r:Rat))) : Rat)*(1-z-p) ≤ ((r-size (sole G P i):Int):Rat) := by
  let B := closeTo G P i (z*(r:Rat))
  let d := r-size (sole G P i)
  have nd : 0 ≤ (d:Rat) := Rat.intCast_nonneg.mpr (Int.sub_nonneg.mpr (h.limit i pi))
  obtain ⟨k,lo,hi,l,either⟩ := lastFits _ (1-z-p) nd (sz B)
  by_cases ok : k=size B
  · rw [ok] at l
    exact l
  have bad := either.resolve_left ok
  obtain ⟨x,b,top⟩ := minOn (P:=B) (fun x => -width G P i x) (someP (by omega))
  have upper (y : V) (by' : B y) : size (misses G (sole G P i) y) ≤ width G P i x := by
    have u := top y by'
    change width G P i y ≤ width G P i x
    omega
  have q := sharpQuota h (h.rows i pi) (B:=B) (fun _ c u => u.1 c)
    upper (k:=k+1) (by omega) (by omega)
  have cast := Rat.intCast_le_intCast.mpr q
  simp only [Rat.intCast_mul,Rat.intCast_add,Rat.intCast_sub,Rat.intCast_ofNat] at cast
  have k1 : 0 ≤ (k:Rat)+1 := by have := Rat.intCast_nonneg.mpr lo; grind
  have prev : ((k:Rat)+1-1)*(1-z-p) ≤ (d:Rat) := by
    rw [show (k:Rat)+1-1 = (k:Rat) by grind]
    exact l
  refine False.elim (sparseCut hr er nd cb s sp k1 b.2 prev bad ?_)
  unfold d
  rw [Rat.intCast_sub]
  exact cast

end FixGraph.Front.Inversion

set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.sharpQuota
set_option pp.fullNames true in
#print axioms FixGraph.Front.Inversion.closeBound
