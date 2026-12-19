/- Derived from OwnerBounds.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Adapted imports and estimates for the three-row argument in the 1,760 proof. -/
import LowNewAllHigh
import LowNewRankBase

noncomputable section
open Classical FixGraph FixGraph.Front FixGraph.Front.Replacement FixGraph.Front.Route
namespace Private617.Rank
set_option maxHeartbeats 5600000
set_option maxRecDepth 28000
variable {V : Type} [Space V] {D Y i j : V}
variable {G : Graph V} {P : V → Prop} {π : V → V} {r : Int} {e : Rat}
variable {B : Box}

theorem highOwner (F : Frame G P r) (m : cap G (allV V) r) (pi : P i)
    (w : cheapest G P π) (pe : 0 ≤ e) (unit : e*((r-1:Int):Rat)=1)
    {ε u k : Rat} (sl : e+e*e ≤ ε) {K : V → Rat}
    (rate : ∀ j, senders P i j →
       (∀ x, π x=i → G.adj x j → Route.loss G (sole G P i) e x ≤ u) ∧ 0 ≤ K j ∨
       ∃ Q W, Rate u ε Q W (K j) ∧ deficit G P r e i*deficit G P r e j ≤ Q)
    (maxK : rows (senders P i) (fun j => deficit G P r e j*K j) ≤ k) :
    2*missing G π e i ≤ 2*u*owned G P π e i+owned G P π e i*owned G P π e i+
      2*k*deficit G P r e i := by
  have p := ownerPrice F m pi w pe unit sl (K:=K) rate
  have z := rowMoney F pi w e u p
  have eq : rows (other P i) (fun j => prod (sole G P i) (sole G P j) e r*K j) =
      deficit G P r e i*rows (senders P i) (fun j => deficit G P r e j*K j) := by
    rw [← qMul]
    apply qEq
    intro j _
    exact Rat.mul_assoc _ _ _
  rw [eq] at z
  have c := Rat.mul_le_mul_of_nonneg_left maxK (deficitPos F pe pi)
  unfold missing owned
  grind

def FeeSlot (i : Band) (T : Table Rat) (j : Band) : Rat :=
  if i=j ∧ i≠.rest then 0 else T.get j

theorem classSum (F : Frame G P r) (pe : 0 ≤ e) (unit : e*((r-1:Int):Rat)=1)
    (f : Fits B P D Y (deficit G P r e)) (pi : P i) (T : Table Rat)
    (p : ∀ b, 0 ≤ T.get b) :
    let s := FeeSlot (band D Y i) T
    rows (senders P i) (fun j => deficit G P r e j*T.get (band D Y j)) ≤
      B.b*s .first+B.y*s .second+(1-B.a-B.x)*T.rest := by
  intro s
  let d := deficit G P r e
  have non := deficitPos F pe pi
  have a : 0 ≤ d i*s (band D Y i) := by
    apply Rat.mul_nonneg non
    unfold s FeeSlot
    split
    · exact Rat.le_refl
    · exact p _
  have paid : rows (senders P i) (fun j => d j*T.get (band D Y j)) ≤
      rows P (fun j => d j*s (band D Y j)) := by
    rw [rowsFocus pi]
    refine Rat.le_trans ?_ (show rows (senders P i) (fun j => d j*s (band D Y j)) ≤ _ by grind)
    apply qMono
    intro j pj
    have hj : ¬(band D Y i=band D Y j ∧ band D Y i≠.rest) := by
      rintro ⟨eq,ne⟩
      cases h : band D Y i with
      | first => exact pj.2 ((firstBand.mp (eq.symm.trans h)).trans (firstBand.mp h).symm)
      | second => exact pj.2 (((secondBand f.diff).mp (eq.symm.trans h)).trans
          ((secondBand f.diff).mp h).symm)
      | rest => exact ne h
    rw [show s (band D Y j)=T.get (band D Y j) from if_neg hj]
    exact Rat.le_refl

  have pY : senders P D Y := ⟨f.snd,Ne.symm f.diff⟩
  have l := deficitBudget F pe unit
  rw [rowsFocus f.fst,rowsFocus pY] at l paid
  have lv : rows (senders (senders P D) Y) d ≤ 1-B.a-B.x := by
    have := f.peak.1
    have := f.next.1
    unfold d
    grind
  have rem : rows (senders (senders P D) Y) (fun j => d j*s (band D Y j)) =
      rows (senders (senders P D) Y) d*T.rest := by
    rw [←qRight]
    apply qEq
    intro j pj
    have no : ¬(band D Y i=.rest ∧ band D Y i≠.rest) := fun h => h.2 h.1
    rw [bandRest pj,show s .rest=T.rest from if_neg no]
  rw [rem,bandD,bandY f.diff] at paid
  have paid0 (j : Band) : 0 ≤ s j := by
    unfold s FeeSlot
    split
    · exact Rat.le_refl
    · exact p _
  have x : d D*s .first ≤ B.b*s .first :=
    Rat.mul_le_mul_of_nonneg_right f.peak.2 (paid0 _)
  have y : d Y*s .second ≤ B.y*s .second :=
    Rat.mul_le_mul_of_nonneg_right f.next.2 (paid0 _)
  have z := Rat.mul_le_mul_of_nonneg_right lv (show 0 ≤ T.rest from p .rest)
  change rows (senders P i) (fun j => d j*T.get (band D Y j)) ≤ _
  grind

end Private617.Rank
set_option pp.fullNames true in
#print axioms Private617.Rank.highOwner
set_option pp.fullNames true in
#print axioms Private617.Rank.classSum
