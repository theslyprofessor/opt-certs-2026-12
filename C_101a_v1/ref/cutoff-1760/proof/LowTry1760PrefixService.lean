/- Derived from PrefixService.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import GreedyService
import LowTry1760ColumnPrice
import LowTry1760CopyCap
import Counting

noncomputable section
open Classical Private617
namespace FixGraph.Front.Replacement
set_option maxHeartbeats 3200000
set_option maxRecDepth 60000

variable {V U : Type}

private theorem accAppend (f : V → Int) (l k : List V) :
    acc f (l++k) = acc f l + acc f k := by
  induction l with
  | nil => simp [acc]
  | cons a l ih => simp [acc,ih,Int.add_assoc]

private theorem accFiber (f : V × U → Int) (x : V) (l : List U) :
    acc f (l.map (Prod.mk x)) = acc (fun a => f (x,a)) l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [acc,ih]

variable [Space V] [Space U]
variable {G : Graph V} {P L W : V → Prop}

theorem sumPairs (f : V × U → Int) :
    sum f = sum (fun x => sum (fun a => f (x,a))) := by
  change acc f (pairs (Space.points (V:=V)) (Space.points (V:=U))) =
    acc (fun x => sum (fun a => f (x,a))) (Space.points (V:=V))
  unfold pairs
  induction (Space.points (V:=V)) with
  | nil => rfl
  | cons x l ih =>
    rw [List.flatMap_cons,accAppend,accFiber,ih,acc]
    rfl

theorem sizePairs (T : V → Prop) :
    size (fun d : V × U => T d.1) = num U * size T := by
  unfold size
  rw [sumPairs]
  simp only [const,mul]

def active (G : Graph V) (L W : V → Prop) (x : V) :=
  W x ∧ ∃ i, L i ∧ G.adj x i

def columns (G : Graph V) (P L : V → Prop) (x z : V) :=
  ∃ i, L i ∧ G.adj x i ∧ misses G (sole G P i) x z

def OneLight (G : Graph V) (L W : V → Prop) :=
  ∀ x i j, W x → L i → L j → G.adj x i → G.adj x j → i=j

/-- Ties are included in full. -/
def through (G : Graph V) (P W : V → Prop) (i x y : V) :=
  W y ∧ G.adj y i ∧
    size (misses G (sole G P i) y) ≤ size (misses G (sole G P i) x)

/-- The prefix price in integer units. n is the common denominator and
m i denotes n times the per-column load cap in row i. -/
def PaidPrefixes (G : Graph V) (P L W : V → Prop) (n : Int) (m : V → Int) :=
  ∀ i x, L i → W x → G.adj x i →
    n * size (through G P W i x) ≤ size (misses G (sole G P i) x) * m i

omit [Space V] in
theorem columnsAt (oneLight : OneLight G L W) {x i : V} (wx : W x)
    (li : L i) (a : G.adj x i) (z : V) :
    columns G P L x z ↔ misses G (sole G P i) x z := by
  constructor
  · rintro ⟨j,lj,e,q⟩
    rw [oneLight x i j wx li lj a e]
    exact q
  · exact fun p => ⟨i,li,a,p⟩

theorem columnAt (subL : ∀ i, L i → P i) {i z : V}
    (li : L i) (s : sole G P i z) (m : V → Int) :
    colCap G P L m z = m i := by
  have e : colCap G P L m z = onS (fun j => j=i) m := by
    apply eq
    intro j
    by_cases p : j=i
    · subst j
      rw [rowVector,pos li,pos s,pos rfl]
      simp
    · rw [neg p,Int.zero_mul,rowVector]
      by_cases lj : L j
      · have no : ¬sole G P j z := fun h => p (s.2 j (subL j lj) h.1)
        rw [neg no,Int.mul_zero]
      · rw [neg lj,Int.zero_mul,Int.zero_mul]
  exact e.trans (onOne i m)

theorem prefixFunds {m : V → Int} (subL : ∀ i, L i → P i)
    (oneLight : OneLight G L W) (paid : PaidPrefixes G P L W (num U) m) :
    let S := fun d : V × U => active G L W d.1
    let Q := fun d : V × U => columns G P L d.1
    let rank := fun d => size (Q d)
    ∀ d, S d → size (earlier S Q rank d) ≤ onS (Q d) (colCap G P L m) := by
  intro S Q rank d sd
  obtain ⟨wx,i,li,edge⟩ := sd
  have here : ∀ z, Q d z ↔ misses G (sole G P i) d.1 z :=
    columnsAt oneLight wx li edge
  have e : onS (Q d) (colCap G P L m) = size (misses G (sole G P i) d.1) * m i := by
    have c : onS (Q d) (colCap G P L m) = onS (Q d) (fun _ => m i) :=
      onEq fun z h => columnAt subL li ((here z).mp h).1 m
    rw [c,onConst,szEq here]
  have inc : size (earlier S Q rank d) ≤
      size (fun a : V × U => through G P W i d.1 a.1) := by
    apply sizeMono
    intro a ha
    have wa : W a.1 := ha.1.1
    have supports : G.adj a.1 i := by
      rcases ha.2.2 with same | ⟨z,u,v⟩
      · rw [same]
        exact edge
      · obtain ⟨j,lj,ej,t⟩ := u
        have ji := ((here z).mp v).1.2 j (subL j lj) t.1.1
        rw [←ji]
        exact ej
    have other : ∀ z, Q a z ↔ misses G (sole G P i) a.1 z :=
      columnsAt oneLight wa li supports
    have h : size (Q a) ≤ size (Q d) := ha.2.1
    rw [szEq other,szEq here] at h
    exact ⟨wa,supports,h⟩
  rw [sizePairs] at inc
  rw [e]
  exact Int.le_trans inc (paid i d.1 li wx edge)

/-- Each atom of each supported demand gets a missed column. -/
theorem service {m : V → Int} (subL : ∀ i, L i → P i)
    (oneLight : OneLight G L W) (low : ∀ i, L i → 0 ≤ m i)
    (paid : PaidPrefixes G P L W (num U) m) :
    ∃ σ : V → U → V, (∀ a, Legal G P L W (fun x => σ x a)) ∧
      ∀ i z, L i → sole G P i z → totals (useColumn G L W σ) z ≤ m i := by
  let S := fun d : V × U => active G L W d.1
  let Q := fun d : V × U => columns G P L d.1
  let rank := fun d => size (Q d)
  have non (z : V) : 0 ≤ colCap G P L m z := by
    apply nonneg
    intro i
    unfold rowVector
    by_cases li : L i
    · rw [pos li,Int.one_mul]
      exact Int.mul_nonneg (low i li) (nn _)
    · simp [neg li]
  obtain ⟨f,ok,bill⟩ := greedyService S Q rank (colCap G P L m) Prod.fst non
    (prefixFunds subL oneLight paid)
  let σ := fun x a => f (x,a)
  refine ⟨σ,?_,?_⟩
  · intro a x i wx li edge
    have ax : S (x,a) := ⟨wx,i,li,edge⟩
    have t := (columnsAt (P:=P) oneLight wx li edge _).mp (ok (x,a) ax)
    exact ⟨t.1,fun e => t.2 (G.sym e)⟩
  · intro i z li az
    have e : totals (useColumn G L W σ) z = occupancy S f z := by
      unfold occupancy size
      rw [sumPairs]
      simp only [totals,useColumn,S,active,σ,and_assoc]
    rw [e,←columnAt subL li az m]
    exact bill z

/-- Input consists of the actual residual set, prefix prices and the
weighted union bound. The proof constructs an unblocked service, marks
fresh original edges once, verifies its cost and forces the cap. -/
theorem prefixExcess {r R prev i : Nat} {u B price : Rat} {v : Row}
    (hr : 1760 ≤ r)
    (st : Stop G P (r:Int) R prev B v i u L)
    (test : residualTest G r v i u)
    (bound : cap G (allV V) (r:Int)) (free : Free G (allV V) P)
    (oneLight : OneLight G L W) (n : 0 < num U) {m : V → Int}
    (low : ∀ j, L j → 0 ≤ m j)
    (paid : PaidPrefixes G P L W (num U) m) :
    let k := ((v.n+i:Nat):Int)
    let ρ := (r:Rat)⁻¹
    let d := ((size W-k*(r:Int):Int):Rat)*ρ
    d ≤ 1 →
    (rowPrice G P L W (num U) m:Rat)*ρ*ρ ≤ (num U:Rat)*((num U:Rat)*price) →
    v.mult*price - (beta G W r k:Rat)*ρ*ρ ≤ err v v.mult (1/(1760:Rat)) u k d →
    d < v.x := by
  obtain ⟨σ,legal,costs⟩ := service st.sub oneLight low paid
  exact columnExcess (price:=price) hr st test bound free n legal low costs

end FixGraph.Front.Replacement

set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.prefixFunds
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.service
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.prefixExcess
