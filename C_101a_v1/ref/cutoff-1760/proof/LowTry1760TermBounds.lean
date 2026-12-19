/- Derived from TermBounds.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760ZeroTerms
noncomputable section
open Classical Private617
namespace FixGraph.Front.Replacement
set_option maxHeartbeats 3400000
set_option maxRecDepth 60000

theorem ltChain {a b c : Rat} (h : a<b) (f : b<c) : a<c := by grind

theorem scaledDiv {x y a C : Rat} (hy : 0 < y)
    (bound : a*(x/y) ≤ C) : a*x ≤ C*y := by
  have k := Rat.mul_le_mul_of_nonneg_right bound (Rat.le_of_lt hy)
  rw [Rat.mul_assoc,Rat.div_mul_cancel (show y≠0 by grind)] at k
  exact k

theorem unitDiv {x y a C : Rat} (hy : 0 < y) (hx : 0 < x)
    (bound : (a/x)/y ≤ C) : a ≤ C*y*x :=
  (divRight hx).mp ((divRight hy).mp bound)

theorem positiveTerms {v : Row} {e : Rat} (ok : ZeroGuards v e) :
    0 ≤ (load v e 0 v.p0).cap ∧ 0 ≤ (load v e 0 v.p0).c := by
  obtain ⟨hc,hp⟩ := zeroTerms v e
  rw [hc,hp]
  let b := 1-(v.m+e)/2
  have pos : 0 < b := ltChain ok.w (ltChain ok.V ok.below)
  have x := Rat.le_of_lt (Rat.inv_pos.mpr pos)
  have a : 0 ≤ v.m/b := by
    rw [Rat.div_def]
    exact Rat.mul_nonneg (Rat.le_of_lt ok.mass) x
  have z : 0 ≤ 1/b := by rw [Rat.div_def,Rat.one_mul]; exact x
  exact ⟨Rat.le_trans a (Rat.le_trans (maxBoth _ _).2 (maxBoth _ _).2),
    Rat.le_trans z (Rat.le_trans (maxBoth _ _).1 (maxBoth _ _).2)⟩

theorem tinyBounds {v : Row} {e C c : Rat}
    (g : ZeroGuards v e)
    (small : tiny0 v ≤ C) (u : 1+max (v.p0/v.w) (v.p/v.V) ≤ c) :
    v.a*(v.w+v.p0) ≤ C*v.w*(1-v.w-v.p0) ∧
    v.a*(v.V+v.p) ≤ C*v.V*(1-v.V-v.p) ∧
    v.w+v.p0 ≤ c*v.w ∧ v.V+v.p ≤ c*v.V := by
  have d := g.V
  have pq := g.pad
  have r := g.pV
  have pw := g.w
  have pv := ltChain pw d
  have pad : 0 < 1-v.w-v.p0 := by grind
  let f := fun z p : Rat => (z+p)/(z*(1-z-p))
  have t := maxBoth (f v.w v.p0) (f v.V v.p)
  have b := Rat.le_of_lt g.pos
  have a0 := scaledDiv (Rat.mul_pos pw pad) (Rat.le_trans
    (Rat.mul_le_mul_of_nonneg_left t.1 b) small)
  have a1 := scaledDiv (Rat.mul_pos pv r) (Rat.le_trans
    (Rat.mul_le_mul_of_nonneg_left t.2 b) small)
  have z := maxBoth (v.p0/v.w) (v.p/v.V)
  have c0 := (divRight pw).mp (show v.p0/v.w ≤ c-1 by grind)
  have c1 := (divRight pv).mp (show v.p/v.V ≤ c-1 by grind)
  exact ⟨by rw [Rat.mul_assoc C]; exact a0,by rw [Rat.mul_assoc C]; exact a1,by grind,by grind⟩

theorem improvedBounds {A M V X b C c : Rat}
    (p1 : 0 ≤ A) (pq : 0 < A/M)
    (branch : b-V<X ∧ V < b-A/M) (pv : 0 < V) (px : 0 < X)
    (u : large0 A M V X b ≤ C) (v : other0 A M V X b ≤ c) :
    1 ≤ c*(1+A/M)*(b-A/M) ∧ 1 ≤ c*(1+X)*V ∧
    M ≤ C*(b-A/M) ∧ A ≤ C*X*V := by
  simp only [large0,other0,if_pos branch] at u v
  have pt := ltChain pv branch.2
  have h := maxBoth (M*(1/(b-A/M))) (A*max 0 (1/X-0)/V)
  have g := maxBoth ((1/(b-A/M))/(1+A/M)) (1/(1+X)/V)
  have b0 := (divRight pv).mp (Rat.le_trans h.2 u)
  have b1 := scaledDiv pt (Rat.le_trans h.1 u)
  have x := Rat.mul_le_mul_of_nonneg_left (maxBoth 0 (1/X-0)).2 p1
  have t := scaledDiv px (show A*(1/X) ≤ C*V by grind)
  have f := unitDiv pv (show 0<1+X by grind) (Rat.le_trans g.2 v)
  have s := unitDiv (show 0<1+A/M by grind) pt (Rat.le_trans g.1 v)
  exact ⟨s,by grind,by grind,by grind⟩

theorem ordinaryBounds {A M V X b C c : Rat}
    (branch : ¬(b-V<X ∧ V < b-A/M)) (pv : 0 < V) (vb : V < b)
    (u : large0 A M V X b ≤ C) (v : other0 A M V X b ≤ c) :
    1 ≤ c*(1+(b-V))*V ∧
    (V < b-A/M → M ≤ C*(b-A/M) ∧ A ≤ C*(b-V)*V) ∧
    (¬V < b-A/M → M ≤ C*V) := by
  simp only [large0,other0,if_neg branch] at u v
  have a := unitDiv (show 0 < 1+b-V by grind) pv v
  refine ⟨by grind,?_,?_⟩
  · intro h
    rw [if_pos h] at u
    have q := maxBoth (A*(1/V)/(b-V)) (M*(1/(b-A/M)))
    have f := scaledDiv (ltChain pv h) (Rat.le_trans q.2 u)
    have p := (divRight (show 0 < b-V by grind)).mp (Rat.le_trans q.1 u)
    have t := scaledDiv pv p
    exact ⟨by grind,by grind⟩
  · intro h
    rw [if_neg h] at u
    have f := scaledDiv pv u
    rw [Rat.mul_one] at f
    exact f

end FixGraph.Front.Replacement
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.improvedBounds
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.ordinaryBounds
