/- Derived from CopyCharge.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760CopyPrice
import LowTry1760ScalePrice
noncomputable section
open Classical Private617
namespace FixGraph.Front.Replacement
set_option maxHeartbeats 3600000
set_option maxRecDepth 60000

variable {V U : Type} [Space V] [Space U]
variable {G : Graph V} {P L W : V → Prop} {w : V → Rat} {m : V → Int}
variable {A : V × U → Prop}

omit [Space U] in
theorem columnPairs {n : Int} (subL : ∀ i, L i → P i)
    (nm : ∀ i, (n:Rat)*w i=(m i:Rat)) (G : Graph V) :
    (contact (rowEdge G P L) (colCap G P L m) (colCap G P L m):Rat) =
      (n:Rat)*((n:Rat)*pairPart G P L w) := by
  have a : contact G.adj (colCap G P L m) (fun z => 0 * I (P z))=0 := by
    simp only [contact,Int.zero_mul,Int.mul_zero,const]
  have c := rowPriceEq G P L P subL 0 m
  rw [twiceT,a,rowPrice] at c
  simp only [Int.mul_zero,Int.zero_mul,Int.zero_add] at c
  rw [c,←qCast,pairPart,←qMul,←qMul]
  apply qEq
  intro i _
  rw [←qCast,←qMul,←qMul]
  apply qEq
  intro j _
  simp only [Rat.intCast_mul,←nm,eRow]
  grind

theorem columnOriginals (inside : ∀ z, A z → W z.1)
    (G : Graph V) (P L : V → Prop) (m : V → Int) :
    contact G.adj (colCap G P L m) (wt A) =
      onS L (fun i => m i * onS W (fun x => wt A x * deg G (sole G P i) x)) := by
  change contact G.adj (fun z => sum (fun i => rowVector G P L m i z)) _ = _
  rw [←contactLeft G.adj (rowVector G P L m)]
  apply eq
  intro i
  rw [contactSym (E:=G.adj) (fun _ _ => G.sym)]
  unfold contact onS
  dsimp only
  rw [←mul,←mul]
  apply eq
  intro x
  by_cases h : W x
  · rw [pos h,Int.one_mul]
    unfold deg onS
    rw [←mul,←mul,←mul]
    apply eq
    intro z
    unfold rowVector
    grind
  · rw [wtOutside inside h,neg h]
    simp only [Int.zero_mul,const,Int.mul_zero]

theorem scaleCross (inside : ∀ z, A z → W z.1)
    (nm : ∀ i, (num U:Rat)*w i=(m i:Rat)) {s : V → Rat}
    (hw : ∀ x, (num U:Rat)*s x=(wt A x:Rat)) (G : Graph V) (P L : V → Prop) :
    (contact G.adj (colCap G P L m) (wt A):Rat) =
      (num U:Rat)*((num U:Rat)*pEdges G P L W w s) := by
  rw [columnOriginals inside,←qCast,pEdges,←qMul,←qMul]
  apply qEq
  intro i _
  rw [Rat.intCast_mul,←qCast,←qMul,←qMul,←qMul,←qMul]
  apply qEq
  intro x _
  rw [Rat.intCast_mul,←nm,←hw]
  grind

theorem weightedCopies (inside : ∀ z, A z → W z.1)
    (subL : ∀ i, L i → P i) {σ : V → U → V}
    (legal : ∀ a, Legal G P L W (fun x => σ x a))
    (loads : ∀ z, totals (useColumn G L W σ) z ≤ colCap G P L m z)
    (nm : ∀ i, (num U:Rat)*w i=(m i:Rat)) {s : V → Rat}
    (hw : ∀ x, (num U:Rat)*s x=(wt A x:Rat)) :
    (vol (linked G L σ) A:Rat) - (vol (pull G Prod.fst) A:Rat) ≤
      (num U:Rat)*((num U:Rat)*(2*pEdges G P L W w s+pairPart G P L w)) := by
  have u := Rat.intCast_le_intCast.mpr (copyPrice inside legal loads)
  rw [Rat.intCast_sub,Rat.intCast_add,Rat.intCast_mul,Rat.intCast_ofNat,
    scaleCross inside nm hw,columnPairs subL nm] at u
  grind

end FixGraph.Front.Replacement
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.weightedCopies
