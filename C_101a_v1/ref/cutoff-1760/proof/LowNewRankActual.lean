/- Derived from RankActual.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Adapted imports and estimates for the three-row argument in the 1,760 proof. -/
import LowNewRankRoute
import LowNewRankCalibrate
import LowNewTariff
import LowNewVolume

/-! Realization of the endpoint inequalities for the actual cheapest
    assignment, with the largest missed count as the ceiling. -/
noncomputable section
open Classical FixGraph FixGraph.Front FixGraph.Front.Replacement FixGraph.Front.Route
namespace Private617.Rank
set_option maxHeartbeats 5200000
set_option maxRecDepth 14000
variable {V : Type} [Space V]
variable {G : Graph V} {P : V → Prop} {π : V → V} {τ : V → V → Rat}
variable {r : Int} {j i : V}

def owned (G : Graph V) (P : V → Prop) (π : V → V) (e : Rat) (i : V) : Rat :=
  e*(size (extra G P π i):Rat)

def reserve (G : Graph V) (r : Int) (π : V → V) (e : Rat) (i : V) : Rat :=
  (freeMass G r π i:Rat)*e*e/2

def missing (G : Graph V) (π : V → V) (e : Rat) (i : V) : Rat :=
  (debt G (cell π i):Rat)*e*e/2

def toll (G : Graph V) (P : V → Prop) (r : Int) (τ : V → V → Rat)
    (π : V → V) (e : Rat) (i j : V) : Rat :=
  sent (pairD G P r τ π) (pairP G P r τ π) i j e

theorem actualTypes (G : Graph V) (P : V → Prop) (r : Int)
    (τ : V → V → Rat) (π : V → V) :
    Types G P r τ π (pairD G P r τ π) (pairP G P r τ π) :=
  ⟨fun _ _ _ _ => twistD,fun _ _ _ _ => twistP,
    fun _ _ _ _ v => v.1,fun _ _ _ _ v => v.1,fun _ _ _ _ v => v.2⟩

theorem ownedPos (G : Graph V) (P : V → Prop) (π : V → V) {e : Rat}
    (pe : 0 ≤ e) (i : V) : 0 ≤ owned G P π e i :=
  Rat.mul_nonneg pe (Rat.intCast_nonneg.mpr (sz _))

theorem reservePos (F : Frame G P r) (π : V → V) {e : Rat}
    (pe : 0 ≤ e) (j : V) : 0 ≤ reserve G r π e j := by
  have a := Rat.mul_nonneg (Rat.mul_nonneg
    (Rat.intCast_nonneg.mpr (freeNonneg F π j)) pe) pe
  unfold reserve
  grind

theorem reserveEq (w : cheapest G P π) {e : Rat} (unit : e*((r-1:Int):Rat)=1)
    (j : V) :
    reserve G r π e j = missing G π e j + deficit G P r e j-owned G P π e j := by
  have u := congrArg (fun t : Rat =>
    t*(e*(((size (cell π j):Rat)-(r:Rat))))) unit
  have z := congrArg (fun t : Int => (t:Rat)) (cutSize (cellSplit w j))
  have a := congrArg (fun t : Rat => e*t) z
  unfold reserve freeMass missing deficit owned
  simp only [Rat.intCast_mul,Rat.intCast_sub,Rat.intCast_ofNat,Rat.intCast_add] at u a ⊢
  grind

theorem tollEq (G : Graph V) (P : V → Prop) (r : Int) (τ : V → V → Rat)
    (π : V → V) (e : Rat) (i j : V) :
    toll G P r τ π e i j = (e*e/2)*(fees G P r τ π i j:Rat) := by
  unfold toll sent mass
  rw [←totalFees,Rat.intCast_add]
  grind

theorem tollPos (G : Graph V) (P : V → Prop) (r : Int) (τ : V → V → Rat)
    (π : V → V) {e : Rat} (pe : 0 ≤ e) (i j : V) :
    0 ≤ toll G P r τ π e i j := by
  rw [tollEq]
  have h := Rat.mul_nonneg pe pe
  have a : 0 ≤ fees G P r τ π i j := FixGraph.nonneg (fun _ => sz _)
  exact Rat.mul_nonneg (by grind) (Rat.intCast_nonneg.mpr a)

theorem tollSelf (F : Frame G P r) (K : cap G (allV V) r)
    (gate : Gates G P r τ) (w : cheapest G P π) (e : Rat) (j : V) :
    toll G P r τ π e j j = 0 := by
  have no (x y : V) : ¬charge G P r τ π j j x y :=
    fun a => (pay F K gate w a).2.1 rfl
  have z (x : V) : size (charge G P r τ π j j x) = 0 := by
    unfold size
    rw [FixGraph.eq (fun y => neg (no x y)),const,Int.mul_zero]
  rw [tollEq,fees,FixGraph.eq z,const,Int.mul_zero,Rat.intCast_ofNat,Rat.mul_zero]

theorem tollBalance (F : Frame G P r) (K : cap G (allV V) r)
    (gate : Gates G P r τ) (w : cheapest G P π) (e : Rat) (i : V) :
    rows P (toll G P r τ π e i) = missing G π e i := by
  have h := qEq (L:=P) (fun j _ => tollEq G P r τ π e i j)
  rw [h,qMul,qCast,allFees F K gate w]
  unfold missing
  grind

theorem tollInbound (F : Frame G P r) (K : cap G (allV V) r)
    (gate : Gates G P r τ) (w : cheapest G P π) (e : Rat) (j : V) :
    rows (senders P j) (fun i => toll G P r τ π e i j) =
      (e*e/2)*(onS P (fun i => fees G P r τ π i j):Rat) := by
  rw [qRestrict (S:=senders P j) (L:=P) (fun _ h => h.1),←qCast,←qMul]
  apply qEq
  intro i pi
  rw [←tollEq]
  by_cases a : i=j
  · subst i
    rw [tollSelf F K gate w,Rat.mul_zero]
  rw [pos (show senders P j i from ⟨pi,a⟩),Rat.intCast_ofNat,Rat.one_mul]

theorem actualFailure (F : Frame G P r) (K : cap G (allV V) r)
    (hr : 999 ≤ r) (numV : num V = r*r+1)
    (gate : Gates G P r τ) (w : cheapest G P π) {e : Rat} (pe : 0 < e) :
    ∃ j, P j ∧ reserve G r π e j <
      rows (senders P j) (fun i => toll G P r τ π e i j) := by
  obtain ⟨j,pj,bad⟩ := unavoidable F K hr numV gate w
  refine ⟨j,pj,?_⟩
  rw [tollInbound F K gate w]
  have := Rat.mul_lt_mul_of_pos_left (Rat.intCast_lt_intCast.mpr bad) (Rat.mul_pos pe pe)
  unfold reserve
  grind

/-- The maximum is taken over actual adjacent owners. Empty classes,
    and a maximum of zero, are returned by the left alternative. -/
theorem peakMiss (F : Frame G P r) (K : cap G (allV V) r)
    (w : cheapest G P π) (pj : P j) (ij : i≠j) :
    ∃ N : Int, 0 ≤ N ∧ ceilingAt G P π i j N ∧
      (N=0 ∨ (N-1)*(N-1) ≤ (r-size (sole G P i)-1)*(r-size (sole G P j)-1)+1) := by
  by_cases a : ∃ x, cell π i x ∧ G.adj x j
  · obtain ⟨v,hv,m⟩ := minOn (fun x => -size (misses G (sole G P i) x)) a
    have p := sz (misses G (sole G P i) v)
    refine ⟨_,p,?_,?_⟩
    · intro x hx xj
      have := m x ⟨hx,xj⟩
      omega
    by_cases z : size (misses G (sole G P i) v) = 0
    · exact Or.inl z
    exact Or.inr (minOwnerBound F K w hv.1 pj (Ne.symm ij) hv.2 (by omega))
  exact ⟨0,Int.le_refl _,fun x hx xj => False.elim (a ⟨x,hx,xj⟩),Or.inl rfl⟩

theorem actualCap (F : Frame G P r) (K : cap G (allV V) r)
    (gate : Gates G P r τ) (w : cheapest G P π) (pi : P i) (pj : P j)
    (ij : i≠j) {e : Rat} (pe : 0 ≤ e) :
    ∃ X : Rat, 0 ≤ X ∧
      (X=0 ∨ (X-e)*(X-e) ≤
        (deficit G P r e i-e)*(deficit G P r e j-e)+e*e) ∧
      (∀ x, π x=i → atMost (pairD G P r τ π) (pairP G P r τ π)
        i j x e (owned G P π e i) X) := by
  obtain ⟨n,nn,h,b⟩ := peakMiss F K w pj ij
  refine ⟨e*(n:Rat),Rat.mul_nonneg pe (Rat.intCast_nonneg.mpr nn),?_,
    fun x q => FixGraph.Front.Route.scaled F K gate w pi q nn h pe Rat.le_refl Rat.le_refl⟩
  rcases b with z|z
  · left
    rw [z,Rat.intCast_ofNat,Rat.mul_zero]
  right
  have u := Rat.mul_le_mul_of_nonneg_left (Rat.intCast_le_intCast.mpr z)
    (Rat.mul_nonneg pe pe)
  unfold deficit
  simp only [Rat.intCast_mul,Rat.intCast_sub,Rat.intCast_ofNat,Rat.intCast_add] at u ⊢
  grind

end Private617.Rank
#print axioms Private617.Rank.actualFailure
#print axioms Private617.Rank.actualCap
#print axioms Private617.Rank.tollBalance
#print axioms Private617.Rank.reserveEq
