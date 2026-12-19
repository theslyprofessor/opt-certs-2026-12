/- Derived from HeavyResidual.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760PrefixService

noncomputable section
open Classical Private617
namespace FixGraph.Front.Replacement
set_option maxHeartbeats 3200000
set_option maxRecDepth 60000

variable {V U : Type} [Space V] [Space U]
variable {G : Graph V} {P L W : V → Prop} {r : Int}

/-- All points confined to light supports have been removed. Further
removals of light-heavy doubles are allowed. -/
def HasHeavy (G : Graph V) (P L W : V → Prop) : Prop :=
  ∀ x, W x → ∃ h, P h ∧ ¬L h ∧ G.adj x h

theorem oneFromHeavy (frame : Frame G P r) (subL : ∀ i, L i → P i)
    (heavy : HasHeavy G P L W) : OneLight G L W := by
  intro x i j wx li lj a b
  obtain ⟨k,p,n,e⟩ := heavy x wx
  apply Classical.byContradiction
  intro ij
  rcases (twoNeighbours frame (subL i li) (subL j lj) ij a b).2.2 k p e with u|u
  · exact n (u.symm ▸ li)
  · exact n (u.symm ▸ lj)

private theorem soleAtOne {x k : V} (p : P k) (e : G.adj x k)
    (d : deg G P x = 1) : sole G P k x := by
  refine ⟨e,?_⟩
  intro j pj ej
  apply Classical.byContradiction
  intro ne
  have h := size2 (P:=fun i => P i ∧ G.adj x i) ⟨pj,ej⟩ ⟨p,e⟩ ne
  rw [degSize] at d
  omega

theorem lightDemands (frame : Frame G P r) (subL : ∀ i, L i → P i)
    (heavy : HasHeavy G P L W) {i x : V} (li : L i) (wx : W x) (e : G.adj x i) :
    newly G P L i x := by
  refine ⟨?_,e,?_⟩
  · rcases frame.cover12 x with u|u
    · obtain ⟨k,p,n,a⟩ := heavy x wx
      have ik := (soleAtOne p a u).2 i (subL i li) e
      exact False.elim (n (ik ▸ li))
    · exact u
  · intro j lj ne a
    exact ne (oneFromHeavy frame subL heavy x j i wx lj li a e)

theorem throughBound {R prev i : Nat} {u B : Rat} {v : Row}
    (frame : Frame G P r) (st : Stop G P r R prev B v i u L)
    (heavy : HasHeavy G P L W) {j : V} (lj : L j) (x : V) :
    (size (through G P W j x):Rat) ≤ v.m * (r:Rat) := by
  have s : size (through G P W j x) ≤ size (newly G P L j) := by
    apply sizeMono
    intro y py
    exact lightDemands frame st.sub heavy lj py.1 py.2.1
  exact Rat.le_trans (Rat.intCast_le_intCast.mpr s) (st.stopped j lj)

theorem heavyCount (frame : Frame G P r) (subL : ∀ i, L i → P i)
    (heavy : HasHeavy G P L W) :
    size W ≤ (r-size L)*r + r := by
  let H := fun i => P i ∧ ¬L i
  have count : size P = size H + size L := by
    apply cutSize
    intro i
    by_cases l : L i
    · simp [H,I,l,subL i l]
    · simp [H,I,l]
  have point (x : V) :
      I (W x) ≤ onS H (fun j => I (sole G P j x)) + I (deg G P x = 2) := by
    have low (j : V) := Int.mul_nonneg (nn (H j)) (nn (sole G P j x))
    have n : 0 ≤ onS H (fun j => I (sole G P j x)) := nonneg low
    have s := nn (deg G P x = 2)
    by_cases wx : W x
    · rw [pos wx]
      rcases frame.cover12 x with d|d
      · obtain ⟨k,p,t,e⟩ := heavy x wx
        have l := single low k
        rw [pos (show H k from ⟨p,t⟩),pos (soleAtOne p e d),Int.one_mul] at l
        change 1 ≤ onS H (fun j => I (sole G P j x)) at l
        omega
      · rw [pos d]
        omega
    · rw [neg wx]
      omega
  have total := mono point
  rw [add,←onSum H (fun i x => I (sole G P i x))] at total
  change size W ≤ onS H (fun i => size (sole G P i)) + size (fun x => deg G P x = 2) at total
  have price : onS H (fun i => size (sole G P i)) ≤ onS H (fun _ => r) :=
    onMono fun i h => frame.limit i h.1
  have sizeH : size H = r-size L := by have := frame.order; omega
  rw [onConst,sizeH] at price
  have few := frame.few
  omega

/-- A residual set containing only points with heavy support, together
with paid unblocked prefixes and the weighted union estimate, suffices.
The graph cap after augmentation and the bound d ≤ 1 are derived. -/
theorem heavyExcess {r R prev i : Nat} {u B price : Rat} {v : Row}
    (hr : 1760 ≤ r)
    (frame : Frame G P (r:Int)) (bound : cap G (allV V) (r:Int))
    (st : Stop G P (r:Int) R prev B v i u L)
    (test : residualTest G r v i u)
    (heavy : HasHeavy G P L W) (n : 0 < num U) {m : V → Int}
    (low : ∀ j, L j → 0 ≤ m j)
    (paid : PaidPrefixes G P L W (num U) m) :
    let k := ((v.n+i:Nat):Int)
    let ρ := (r:Rat)⁻¹
    let d := ((size W-k*(r:Int):Int):Rat)*ρ
    (rowPrice G P L W (num U) m:Rat)*ρ*ρ ≤ (num U:Rat)*((num U:Rat)*price) →
    v.mult*price - (beta G W r k:Rat)*ρ*ρ ≤ err v v.mult (1/(1760:Rat)) u k d →
    d < v.x := by
  intro k ρ d funds charge
  have count := heavyCount frame st.sub heavy
  have e : (r:Int) - size L = k := by
    unfold k
    have := st.count
    omega
  rw [e] at count
  have u1 : size W-k*(r:Int) ≤ (r:Int) := by omega
  have rp : 0 < (r:Rat) := Rat.natCast_pos.mpr (by omega)
  have hp : 0 < ρ := Rat.inv_pos.mpr rp
  have unitR : ((r:Int):Rat)*ρ=1 := by
    rw [Rat.intCast_natCast]
    have q : (1:Rat)/(r:Rat)*(r:Rat)=1 := Rat.div_mul_cancel (by grind)
    rw [Rat.div_def,Rat.one_mul,Rat.mul_comm] at q
    exact q
  have g := Rat.mul_le_mul_of_nonneg_right (Rat.intCast_le_intCast.mpr u1) (Rat.le_of_lt hp)
  rw [unitR] at g
  exact prefixExcess hr st test bound frame.free (oneFromHeavy frame st.sub heavy)
    n low paid g funds charge

end FixGraph.Front.Replacement

set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.throughBound
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.heavyCount
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.heavyExcess
