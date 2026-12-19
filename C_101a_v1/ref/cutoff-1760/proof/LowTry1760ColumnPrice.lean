/- Derived from ColumnPrice.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760LoadPrice

noncomputable section
open Classical Private617
namespace FixGraph.Front.Replacement
set_option maxHeartbeats 3200000
set_option maxRecDepth 60000

variable {V U : Type} [Space V] [Space U]
variable {G : Graph V} {P L W : V → Prop}

def rowVector (G : Graph V) (P L : V → Prop) (m : V → Int) (i z : V) :=
  (I (L i) * m i) * I (sole G P i z)

def colCap (G : Graph V) (P L : V → Prop) (m : V → Int) (z : V) :=
  sum (fun i => rowVector G P L m i z)

theorem columnBound {σ : V → U → V} {m : V → Int}
    (legal : ∀ a, Legal G P L W (fun x => σ x a))
    (low : ∀ i, L i → 0 ≤ m i)
    (paid : ∀ i z, L i → sole G P i z → totals (useColumn G L W σ) z ≤ m i)
    (z : V) :
    totals (useColumn G L W σ) z ≤ colCap G P L m z := by
  have non (i : V) : 0 ≤ rowVector G P L m i z := by
    unfold rowVector
    by_cases li : L i
    · rw [pos li,Int.one_mul]
      exact Int.mul_nonneg (low i li) (nn _)
    · simp [neg li]
  by_cases h : ∃ i, L i ∧ sole G P i z
  · obtain ⟨i,li,s⟩ := h
    have e : rowVector G P L m i z = m i := by
      rw [rowVector,pos li,pos s,Int.one_mul,Int.mul_one]
    have b := single non i
    rw [e] at b
    exact Int.le_trans (paid i z li s) b
  · have no (x : V) (a : U) : useColumn G L W σ x a z = 0 := by
      apply neg
      rintro ⟨wx,⟨i,li,e⟩,rfl⟩
      exact h ⟨i,li,(legal a x i wx li e).1⟩
    unfold totals
    simp only [no,const,Int.mul_zero]
    exact nonneg non

theorem contactSets (E : V → V → Prop) (A B : V → Prop) (c d : Int) :
    contact E (fun z => c * I (A z)) (fun w => d * I (B w)) =
    c*d*onS A (fun z => onS B (fun w => I (E z w))) := by
  unfold contact onS
  rw [←mul]
  apply eq
  intro z
  rw [←mul,←mul]
  apply eq
  intro w
  grind

theorem rowFiber (subL : ∀ i, L i → P i) {i j : V} (li : L i) (lj : L j) :
    onS (sole G P i) (fun z => onS (sole G P j) (fun w => I (rowEdge G P L z w))) =
      I (i≠j) * onS (sole G P i) (deg G (sole G P j)) := by
  rw [←onMul]
  apply onEq
  intro z az
  unfold deg
  rw [←onMul]
  apply onEq
  intro w bw
  have e : rowEdge G P L z w ↔ i≠j ∧ G.adj z w := by
    constructor
    · rintro ⟨edge,k,l,u,v,ne,s,t⟩
      have ki := az.2 k (subL k u) s.1
      have lj' := bw.2 l (subL l v) t.1
      exact ⟨fun same => ne (ki.trans (same.trans lj'.symm)),edge⟩
    · exact fun h => ⟨h.2,i,j,li,lj,h.1,az,bw⟩
  rw [e,both]

/-- n is the common denominator. The first term doubles the row-to-W
contacts. The second sums over ordered pairs of distinct light rows. -/
def rowPrice (G : Graph V) (P L W : V → Prop) (n : Int) (m : V → Int) :=
  2 * (n * onS L (fun i => m i * onS (sole G P i) (deg G W))) +
  onS L (fun i => onS L (fun j =>
    m i * m j * I (i≠j) * onS (sole G P i) (deg G (sole G P j))))

theorem rowPriceEq (G : Graph V) (P L W : V → Prop) (subL : ∀ i, L i → P i)
    (n : Int) (m : V → Int) :
    twiceT G P L W n (colCap G P L m) = rowPrice G P L W n m := by
  let R := rowVector G P L m
  have a : contact G.adj (colCap G P L m) (fun z => n * I (W z)) =
      n * onS L (fun i => m i * onS (sole G P i) (deg G W)) := by
    change contact G.adj (fun z => sum (fun i => R i z)) _ = _
    rw [←contactLeft G.adj R, ←onMul]
    apply eq
    intro i
    unfold R rowVector
    rw [contactSets]
    unfold deg
    grind
  have b : contact (rowEdge G P L) (colCap G P L m) (colCap G P L m) =
      onS L (fun i => onS L (fun j =>
        m i * m j * I (i≠j) * onS (sole G P i) (deg G (sole G P j)))) := by
    change contact _ (fun z => sum (fun i => R i z)) (fun z => sum (fun i => R i z)) = _
    rw [←contactLeft (rowEdge G P L) R]
    apply eq
    intro i
    rw [←contactRight (rowEdge G P L) (R i) R, ←onMul]
    apply eq
    intro j
    unfold R rowVector
    rw [contactSets]
    by_cases li : L i
    · by_cases lj : L j
      · rw [rowFiber subL li lj]
        grind
      · simp [neg lj]
    · simp [neg li]
  rw [twiceT,a,b,rowPrice]

theorem scoreRowPrice {σ : V → U → V} {m : V → Int}
    (subL : ∀ i, L i → P i)
    (legal : ∀ a, Legal G P L W (fun x => σ x a))
    (low : ∀ i, L i → 0 ≤ m i)
    (paid : ∀ i z, L i → sole G P i z → totals (useColumn G L W σ) z ≤ m i) :
    score (bill G L W) σ ≤ rowPrice G P L W (num U) m := by
  rw [←rowPriceEq G P L W subL]
  exact scoreBound legal (columnBound legal low paid)

/-- Stop plus a feasible unblocked service and its union price, without
an augmented graph or a choice of witnesses as hypotheses. -/
theorem columnExcess {r R prev i : Nat} {u B price : Rat} {v : Row}
    (hr : 1760 ≤ r)
    (st : Stop G P (r:Int) R prev B v i u L)
    (test : residualTest G r v i u)
    (bound : cap G (allV V) (r:Int)) (free : Free G (allV V) P)
    {σ : V → U → V} (n : 0 < num U) {m : V → Int}
    (legal : ∀ a, Legal G P L W (fun x => σ x a))
    (low : ∀ j, L j → 0 ≤ m j)
    (paid : ∀ j z, L j → sole G P j z → totals (useColumn G L W σ) z ≤ m j) :
    let k := ((v.n+i:Nat):Int)
    let ρ := (r:Rat)⁻¹
    let d := ((size W-k*(r:Int):Int):Rat)*ρ
    d ≤ 1 →
    (rowPrice G P L W (num U) m:Rat)*ρ*ρ ≤ (num U:Rat)*((num U:Rat)*price) →
    v.mult*price - (beta G W r k:Rat)*ρ*ρ ≤ err v v.mult (1/(1760:Rat)) u k d →
    d < v.x := by
  intro k ρ d small funds charge
  have hρ : 0 ≤ ρ := Rat.le_of_lt (Rat.inv_pos.mpr (Rat.natCast_pos.mpr (by omega)))
  have h := Rat.intCast_le_intCast.mpr (scoreRowPrice st.sub legal low paid)
  have b := Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_right h hρ) hρ
  exact sampledExcess hr st test bound free σ n legal small (Rat.le_trans b funds) charge

end FixGraph.Front.Replacement

set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.columnBound
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.rowPriceEq
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.scoreRowPrice
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.columnExcess
