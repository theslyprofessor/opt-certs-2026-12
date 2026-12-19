/- Derived from RowTest.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760Endpoints
noncomputable section
open Classical
namespace FixGraph.Front
set_option maxHeartbeats 3200000
variable {V : Type} [Space V]
variable {G : Graph V} {P A B W : V → Prop} {r : Int} {i : V}

open Private617
set_option maxRecDepth 60000
variable {C : Type} [Space C]

theorem rowEndpoints (v : Row) {R prev i : Nat} {tail u : Rat}
    (a : rowOK v R prev tail = true) (b : fixed v R i tail u = true) :
    let k : Rat := (v.n+i : Nat)
    let e := 1/(R:Rat)
    2 ≤ v.mult ∧ 1 ≤ k ∧ 0 < v.x ∧ v.x < 1 ∧ 3 ≤ v.n ∧
    testGap k v.mult e v.x (err v v.mult e u k v.x) ∧
    testGap k v.mult e 1 (err v v.mult e u k 1) := by
  simp only [rowOK,Bool.and_eq_true,decide_eq_true_eq] at a
  have h := a.1.1.1.1
  have n := h.2.2.2.2.2.2.2.2.1
  have x := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have y := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  simp only [fixed,Bool.and_eq_true,decide_eq_true_eq] at b
  have q := b.1.1.1.1.1.1.1.1.1.1
  have pp : (1:Rat) ≤ (↑(v.n+i:Nat):Rat) := by
    simpa only [Rat.natCast_ofNat] using
      Rat.natCast_le_natCast.mpr (show 1 ≤ v.n+i by omega)
  have small : v.x < 1 := by
    revert y; clear b q a h; intro y
    grind
  exact ⟨h.1,pp,x,small,n,q.1.2,q.2⟩

theorem rowTest (v : Row) {R prev i : Nat} {tail u d : Rat}
    (a : rowOK v R prev tail = true) (b : fixed v R i tail u = true)
    (hr : 0 < R) (dx : v.x ≤ d) (dm : d ≤ 1) :
    let k : Rat := (v.n+i : Nat)
    let e := 1/(R:Rat)
    testGap k v.mult e d (err v v.mult e u k d) := by
  obtain ⟨hl,hk,_,hu,_,p,q⟩ := rowEndpoints v a b
  have nn := Rat.natCast_pos.mpr hr
  have he : 0≤1/(R:Rat) := by rw [Rat.div_def,Rat.one_mul];exact Rat.le_of_lt (Rat.inv_pos.mpr nn)
  let t := (d-v.x)/(1-v.x)
  have den : 0<1-v.x := by grind
  have eqn : t*(1-v.x)=d-v.x := Rat.div_mul_cancel (show 1-v.x≠0 by grind)
  have l : 0≤t := by
    unfold t;rw [Rat.div_def]
    exact Rat.mul_nonneg (by grind) (Rat.le_of_lt (Rat.inv_pos.mpr den))
  have r : t≤1 := by
    apply Classical.byContradiction;intro g
    have h := (Rat.mul_lt_mul_right (c:=1-v.x) den).mpr (show 1<t by grind)
    grind
  have mixD : mix t v.x 1 = d := by unfold mix;grind
  unfold err at p q
  have z := intervalTest l r he hk hl p q
  rw [mixD] at z
  exact z


/-- Whenever the graph construction supplies the required added-edge budget
and the upper excess bound 1, the two tests in the actual checker force d<x. -/
theorem rowRule (c : V → V → C) (s : ∀ x y, c x y = c y x) (j : C)
    (W : V → Prop) (D : V → V → Prop) (hr : 2≤r)
    (colors : num C = r) (caps : ∀ i, cap (layer c s i) (allV V) r)
    (subG : ∀ x y, W x → W y → G.adj x y → (layer c s j).adj x y)
    (v : Row) {R prev i : Nat} {tail u : Rat} (hR : 0 < R)
    (a : rowOK v R prev tail = true) (b : fixed v R i tail u = true)
    {k : Int} (key : k = ((v.n+i:Nat):Int))
    (p : cap (augmented G D) W k)
    {ρ d : Rat} (unitR : (r:Rat)*ρ=1) (pr : 0≤ρ) (limit : ρ≤1/(R:Rat))
    (hs : d=((size W-k*r:Int):Rat)*ρ) (dm : d ≤ 1)
    (charge : 2*v.mult*((cost D W:Rat)*ρ*ρ) - (beta G W r k:Rat)*ρ*ρ ≤
       err v v.mult (1/(R:Rat)) u k d) : d < v.x := by
  obtain ⟨hl,_,hx,_,n,_⟩ := rowEndpoints v a b
  apply Classical.byContradiction;intro ne
  have dx : v.x≤d := by grind
  have hd : 0≤d := Rat.le_trans (Rat.le_of_lt hx) dx
  have hk : 1≤k := by omega
  have hq : (1:Rat) ≤ k := by
    simpa only [Rat.intCast_ofNat] using Rat.intCast_le_intCast.mpr hk
  have t := gapNecessary c s j W D hr hk colors caps subG p unitR limit hl hs hd charge
  have bonus := Rat.mul_nonneg (show 0 ≤ v.mult+(k:Rat)/2 by grind) (Rat.mul_nonneg hd pr)
  have z : testGap k v.mult (1/(R:Rat)) d (err v v.mult (1/(R:Rat)) u k d) := by
    rw [key,Rat.intCast_natCast]
    exact rowTest v a b hR dx dm
  unfold testGap at z
  grind

end FixGraph.Front
set_option pp.fullNames true in
#print axioms FixGraph.Front.rowTest
set_option pp.fullNames true in
#print axioms FixGraph.Front.rowRule
