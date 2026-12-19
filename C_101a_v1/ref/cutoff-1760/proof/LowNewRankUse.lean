/- Derived from RankUse.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Adapted imports and estimates for the three-row argument in the 1,760 proof. -/
import LowNewRankActual

/-! Direct normalized forms of (11) and (15). The same attained X
    controls both the principal slope and the small-sender error. -/
noncomputable section
open Classical FixGraph FixGraph.Front FixGraph.Front.Replacement FixGraph.Front.Route
namespace Private617.Rank
set_option maxHeartbeats 5000000
set_option maxRecDepth 14000
variable {V : Type} [Space V]
variable {G : Graph V} {P : V → Prop} {π : V → V} {τ z : V → V → Rat}
variable {r : Int} {j i : V} {e : Rat}

def MissGuard (e d y X : Rat) : Prop :=
  0 ≤ X ∧ (X=0 ∨ (X-e)*(X-e) ≤ (d-e)*(y-e)+e*e)

theorem MissGuard.coarse {d y X q J E U : Rat} (h : MissGuard e d y X)
    (pe : 0 ≤ e) (ce : e ≤ E) (pd : 0 ≤ d) (py : 0 ≤ y) (dq : d ≤ q) (yj : y ≤ J)
    (lo : E ≤ U) (up : q*J+2*E*E ≤ (U-E)*(U-E)) : X ≤ U := by
  rcases h.2 with a|a
  · grind
  have k := Rat.mul_le_mul_of_nonneg_right dq py
  have l := Rat.mul_le_mul_of_nonneg_left yj (Rat.le_trans pd dq)
  have g := Rat.mul_nonneg pe pd
  have t := Rat.mul_nonneg pe py
  have sq := Rat.mul_nonneg (show 0 ≤ E-e by grind) (show 0 ≤ E+e by grind)
  apply Classical.byContradiction
  intro f
  have := Rat.mul_pos (show 0 < X-e-(U-E) by grind) (show 0 < X-e+(U-E) by grind)
  grind

theorem MissGuard.error {d y X J R : Rat} (h : MissGuard e d y X)
    (pe : 0 < e) (pd : e ≤ d) (pj : 0 ≤ J) (yj : y ≤ J)
    (pr : 0 ≤ R) (cap : e*J ≤ R*R) :
    2*e*X ≤ d*(4*e+R) := by
  apply shiftedMissError pe pd pj pr _ cap
  rcases h.2 with a|a
  · have := Rat.mul_nonneg (show 0 ≤ d-e by grind) pj
    rw [a]
    grind
  have := Rat.mul_le_mul_of_nonneg_left (show y-e ≤ J by grind)
    (show 0 ≤ d-e by grind)
  grind

theorem deficitPos (F : Frame G P r) (pe : 0 ≤ e) (pi : P i) :
    0 ≤ deficit G P r e i :=
  Rat.mul_nonneg pe (Rat.intCast_nonneg.mpr (Int.sub_nonneg_of_le (F.limit i pi)))

theorem deficitGap (F : Frame G P r) (pe : 0 ≤ e) (pi : P i) :
    deficit G P r e i = 0 ∨ e ≤ deficit G P r e i := by
  have u := F.limit i pi
  by_cases h : r-size (sole G P i)=0
  · left
    rw [deficit,h,Rat.intCast_ofNat,Rat.mul_zero]
  right
  have a := Rat.intCast_le_intCast.mpr (show 1 ≤ r-size (sole G P i) by omega)
  rw [Rat.intCast_ofNat] at a
  have b := Rat.mul_le_mul_of_nonneg_left a pe
  rw [Rat.mul_one] at b
  exact b

theorem tollUpper (F : Frame G P r) (K : cap G (allV V) r)
    (gate : Gates G P r τ) (w : cheapest G P π) (pj : P j) (pe : 0 ≤ e) (i : V) :
    toll G P r τ π e i j ≤ missing G π e i := by
  have a := qRestrict (S:=fun k => k=j) (L:=P)
    (fun k h => by rw [h];exact pj) (toll G P r τ π e i)
  rw [rowsOne] at a
  rw [←tollBalance F K gate w,a]
  apply qMono
  intro k _
  by_cases h : k=j
  · rw [pos h,Rat.intCast_ofNat,Rat.one_mul]
    exact Rat.le_refl
  rw [neg h,Rat.intCast_ofNat,Rat.zero_mul]
  exact tollPos G P r τ π pe i k

theorem envelopeCold {t o U s : Rat} (low : t ≤ o) (hs : 0 ≤ s) :
    Envelope (t-o) U s := by
  intro z p _
  have := Rat.mul_nonneg p (show 0 ≤ o-t by grind)
  have := Rat.mul_nonneg p p
  grind

def invoice (G : Graph V) (P : V → Prop) (r : Int) (τ : V → V → Rat)
    (π : V → V) (e : Rat) (j : V) (β : V → Rat) :=
  receipts (pairD G P r τ π) (pairP G P r τ π) (senders P j) j e β

theorem actualEnvelope (F : Frame G P r) (K : cap G (allV V) r)
    (pe : 0 < e) (gate : Gates G P r (rawThreshold z e)) (w : cheapest G P π)
    (pj : P j) {t T : Rat} {β : V → Rat}
    (range : ∀ i, senders P j i → t ≤ z i j ∧ z i j ≤ T)
    (hi : 2*T ≤ e*(top G P r j:Rat))
    (pb : ∀ i, senders P j i → 0 < β i)
    (rate : ∀ i, senders P j i → ∀ X,
        MissGuard e (deficit G P r e i) (deficit G P r e j) X →
        t*(owned G P π e i*T+X*z i j) ≤ β i*z i j*T) :
    Envelope (t-owned G P π e j)
      (invoice G P r (rawThreshold z e) π e j β) (reserve G r π e j) := by
  have le := Rat.le_of_lt pe
  by_cases lo : owned G P π e j < t
  · have opt (i : V) : ∃ X, senders P j i →
        MissGuard e (deficit G P r e i) (deficit G P r e j) X ∧
        (∀ x, π x=i → atMost (pairD G P r (rawThreshold z e) π)
          (pairP G P r (rawThreshold z e) π) i j x e (owned G P π e i) X) := by
      by_cases h : senders P j i
      · obtain ⟨X,nn,cap,cp⟩ := actualCap F K gate w h.1 pj h.2 le
        exact ⟨X,fun _ => ⟨⟨nn,cap⟩,cp⟩⟩
      exact ⟨0,fun u => False.elim (h u)⟩
    let X := fun i => choose (opt i)
    have m := fun i h => choose_spec (opt i) h
    exact routedEnvelope F K gate w (actualTypes G P r _ π) j (X:=X)
      (M:=owned G P π e) (z:=fun i => z i j) le lo range pb
      (fun i h => (m i h).1.1) (fun i h => rate i h (X i) (m i h).1)
      (fun i h => (m i h).2)
      (fun i _ => by rw [thresholdScaled z pe i j]; exact Rat.le_refl) hi
  exact envelopeCold (by grind) (reservePos F π le j)

theorem actualCross (F : Frame G P r) (K : cap G (allV V) r)
    (pe : 0 < e) (unit : e*((r-1:Int):Rat)=1)
    (gate : Gates G P r (rawThreshold z e)) (w : cheapest G P π)
    (pi : P i) (pj : P j) (ij : i≠j) {J : Rat}
    (dJ : deficit G P r e j ≤ J) (strong : J < z i j) :
    ∃ X : Rat, MissGuard e (deficit G P r e i) (deficit G P r e j) X ∧
      ∀ θ : Rat, 0 < θ →
      owned G P π e i*(1-J)+X*(2*(z i j-J)) ≤ θ*(2*(z i j-J))*(1-J) →
      toll G P r (rawThreshold z e) π e i j ≤
        θ*(missing G π e i+deficit G P r e j*(deficit G P r e i-owned G P π e i)
            + e*(1+owned G P π e i+e)) := by
  have le := Rat.le_of_lt pe
  obtain ⟨X,nn,h,b⟩ := actualCap F K gate w pi pj ij le
  refine ⟨X,⟨nn,h⟩,?_⟩
  intro θ pt rate
  have a := thresholdScaled z pe i j
  have g := topScaled G P unit j
  have c := Rat.mul_le_mul_of_nonneg_left (gate.capScore i pi j pj (Ne.symm ij)) le
  have h : e*((size (sole G P j):Rat)-((r-1:Int):Rat)) = e-deficit G P r e j := by
    unfold deficit
    simp only [Rat.intCast_sub,Rat.intCast_ofNat]
    grind
  exact routedCross F K gate w (actualTypes G P r _ π) i j
    le (ownedPos G P π le i) nn pt (by grind) (by grind) rate b
    (by grind) (by grind) (crossScaled F w pj ij pi e le unit)

end Private617.Rank
#print axioms Private617.Rank.MissGuard.coarse
#print axioms Private617.Rank.MissGuard.error
#print axioms Private617.Rank.actualEnvelope
#print axioms Private617.Rank.actualCross
