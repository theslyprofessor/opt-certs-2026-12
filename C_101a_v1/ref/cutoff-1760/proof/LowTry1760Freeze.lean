/- Derived from Freeze.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760ConflictCost
import PairChoice

noncomputable section
open Classical Private617
namespace FixGraph.Front.Replacement
set_option maxHeartbeats 3200000
set_option maxRecDepth 60000

variable {V U : Type} [Space V] [Space U]
variable {G : Graph V} {P L W : V → Prop}

/-- Pair cost on the two supplied option values. Count both orientations.
Repeated points and old edges have cost zero even if the options differ. -/
def bill (G : Graph V) (L W : V → Prop) (x y a b : V) :=
  I (W x) * (I (W y) * I (fresh G L (fun z => if z=x then a else b) x y))

omit [Space V] in
theorem billDiagonal (G : Graph V) (L W : V → Prop) (x a b : V) :
    bill G L W x x a b = 0 := by
  simp [bill,fresh,G.refl,I]

omit [Space V] in
theorem billAt (G : Graph V) (L W : V → Prop) (t : V → V) (x y : V) :
    bill G L W x y (t x) (t y) = I (W x) * (I (W y) * I (fresh G L t x y)) := by
  by_cases h : y=x
  · subst y
    simp [bill,fresh,G.refl,I]
  · simp [bill,fresh,Hit,h]

theorem billTotal (G : Graph V) (L W : V → Prop) (t : V → V) :
    sum (fun x => sum (fun y => bill G L W x y (t x) (t y))) =
      2 * cost (mark G L t) W := by
  rw [cost_exact]
  simp only [billAt,mul,onS]

/-- One assignment works against every independent set and costs at
most the pair expectation. U indexes a common finite denominator. -/
theorem sample {r : Int} (bound : cap G (allV V) r) (free : Free G (allV V) P)
    (subL : ∀ i, L i → P i) (σ : V → U → V) (n : 0 < num U)
    (legal : ∀ a, Legal G P L W (fun x => σ x a)) :
    ∃ t, Legal G P L W t ∧ cap (augmented G (mark G L t)) W (r-size L) ∧
      num U * (num U * (2 * cost (mark G L t) W)) ≤ score (bill G L W) σ := by
  obtain ⟨t,fromLaw,low⟩ := pairChoice (bill G L W) (billDiagonal G L W) σ n
  have ok : Legal G P L W t := by
    intro x i wx li e
    obtain ⟨a,h⟩ := fromLaw x
    rw [h]
    exact legal a x i wx li e
  rw [billTotal] at low
  exact ⟨t,ok,frozenCap bound free subL ok (mark_covers G L W t),low⟩

private theorem scaled {n c s : Int} {price ρ : Rat}
    (hn : 0 < n) (hρ : 0 ≤ ρ) (h : n * (n * (2 * c)) ≤ s)
    (limit : (s:Rat)*ρ*ρ ≤ (n:Rat)*((n:Rat)*price)) :
    2*((c:Rat)*ρ*ρ) ≤ price := by
  have npos := Rat.intCast_pos.mpr hn
  have b := Rat.intCast_le_intCast.mpr h
  simp only [Rat.intCast_mul, Rat.intCast_ofNat] at b
  have left := Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_right b hρ) hρ
  apply Classical.byContradiction
  intro no
  have strict := (Rat.mul_lt_mul_right (c:=(n:Rat)) npos).mpr
    (show price < 2*((c:Rat)*ρ*ρ) by grind)
  have again := (Rat.mul_lt_mul_right (c:=(n:Rat)) npos).mpr strict
  grind

/-- Price bounds twice the expected fresh edge mass in units of (1/r)².
The deterministic cap is now internal to the proof. -/
theorem sampledExcess {r R prev i : Nat} {u B price : Rat} {v : Row}
    (hr : 1760 ≤ r)
    (st : Stop G P (r:Int) R prev B v i u L)
    (test : residualTest G r v i u)
    (bound : cap G (allV V) (r:Int)) (free : Free G (allV V) P)
    (σ : V → U → V) (n : 0 < num U)
    (legal : ∀ a, Legal G P L W (fun x => σ x a)) :
    let k := ((v.n+i:Nat):Int)
    let ρ := (r:Rat)⁻¹
    let d := ((size W-k*(r:Int):Int):Rat)*ρ
    d ≤ 1 →
    (score (bill G L W) σ:Rat)*ρ*ρ ≤ (num U:Rat)*((num U:Rat)*price) →
    v.mult*price - (beta G W r k:Rat)*ρ*ρ ≤ err v v.mult (1/(1760:Rat)) u k d →
    d < v.x := by
  intro k ρ d small funds charge
  obtain ⟨t,ok,_,low⟩ := sample bound free st.sub σ n legal
  have hρ : 0 ≤ ρ := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (by omega)))
  have cmp := scaled n hρ low funds
  have hm := (rowEndpoints v st.row st.checked).1
  have zm : 0 ≤ v.mult := by grind
  have pay := Rat.mul_le_mul_of_nonneg_left cmp zm
  apply stoppedExcess st test bound free ok (mark_covers G L W t) small
  change 2*v.mult*((cost (mark G L t) W:Rat)*ρ*ρ) - (beta G W r k:Rat)*ρ*ρ ≤
    err v v.mult (1/(1760:Rat)) u k d
  grind

end FixGraph.Front.Replacement

set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.billTotal
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.sample
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.sampledExcess
