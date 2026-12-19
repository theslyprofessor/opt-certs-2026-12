/- Derived from StarScalar.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Modified for the 1,760 proof, including dependencies and the new schedule. -/
import LowTry1760RatePivot
import LowTry1760BandPrice
noncomputable section
open Classical Private617
namespace FixGraph.Front.Replacement
set_option maxHeartbeats 4200000
set_option maxRecDepth 60000

variable {J β M b δ e k w μ : Rat}

def firstMax (J β M w : Rat) :=
  if w < 1/2 then
    min (J/2) (max (β/2) (w*J+(1-2*w)*max 0 ((M-1)*β-J)/(2*(M-2))))
  else J/2

/-- No monotonicity assumption on the two budget envelopes is needed. -/
theorem firstCost (m : 2 < M) (nw : 0 ≤ w) (nd : 0 ≤ δ)
    (j : δ+2*b ≤ J) (f : δ+2*(M-1)*b ≤ (M-1)*β)
    (plain : μ ≤ J/2) (raw : μ ≤ b+w*δ) :
    μ ≤ firstMax J β M w := by
  let F := (M-1)*β
  unfold firstMax
  split
  · rename_i h
    apply leMinCaps plain
    let x := max 0 (F-J)/(2*(M-2))
    have den : 0 < 2*(M-2) := by grind
    have hit : x*(2*(M-2))=max 0 (F-J) := Rat.div_mul_cancel (by grind)
    have align : (1-2*w)*max 0 (F-J)/(2*(M-2))=(1-2*w)*x := by
      unfold x
      rw [Rat.div_def,Rat.div_def,Rat.mul_assoc]
    rw [align]
    have l := (maxBoth (β/2) (w*J+(1-2*w)*x)).1
    have r := (maxBoth (β/2) (w*J+(1-2*w)*x)).2
    by_cases u : b ≤ x
    · have a := Rat.mul_le_mul_of_nonneg_left j nw
      have d := Rat.mul_le_mul_of_nonneg_left u (show 0 ≤ 1-2*w by grind)
      grind
    · have more : x ≤ b := by grind
      by_cases c : 1 ≤ 2*(M-1)*w
      · have a := Rat.mul_le_mul_of_nonneg_left f nw
        have d := Rat.mul_le_mul_of_nonneg_left more (show 0 ≤ 2*(M-1)*w-1 by grind)
        have z : F-J ≤ x*(2*(M-2)) := by rw [hit]; exact (maxBoth _ _).2
        have p := Rat.mul_le_mul_of_nonneg_left z nw
        unfold F at *
        grind
      · have a := Rat.mul_le_mul_of_nonneg_right raw (show 0 ≤ M-1 by grind)
        have t := Rat.mul_le_mul_of_nonneg_right (show 2*(M-1)*w ≤ 1 by grind) nd
        apply Rat.le_trans _ l
        apply canR (show 0 < M-1 by grind)
        grind
  · exact plain

theorem firstPeak (tiny : 2*e ≤ 1) (pb : 0 ≤ b) (large : 1 ≤ k)
    (j : δ+2*b ≤ J) :
    k*δ + b/(1-e) ≤ k*J := by
  have a : b/(1-e) ≤ 2*b := by
    apply (divRight (show 0 < 1-e by grind)).mpr
    have := Rat.mul_le_mul_of_nonneg_right tiny pb
    grind
  have d := Rat.mul_le_mul_of_nonneg_right large pb
  have t := Rat.mul_le_mul_of_nonneg_left j (show 0 ≤ k by grind)
  grind

def intervalPrice (bound b μ i j u : Rat) :=
  bound*i/16 ≤ b → b ≤ bound*(j+1)/16 → μ ≤ u

private theorem intervalJoin {bound i j p q u v : Rat}
    (a : intervalPrice bound b μ i j u)
    (d : intervalPrice bound b μ p q v)
    (matchEnd : j+1=p) : intervalPrice bound b μ i q (max u v) := by
  intro lo hi
  by_cases h : b ≤ bound*(j+1)/16
  · exact Rat.le_trans (a lo h) (maxBoth u v).1
  · exact Rat.le_trans (d (by rw [←matchEnd];grind) hi) (maxBoth u v).2

private theorem collapse {bound v : Rat} (low : 0 ≤ b) (hi : b ≤ bound)
    (p : intervalPrice bound b μ 0 15 v) : μ ≤ v := by
  apply p
  · apply canR (show (0:Rat)<16 by grind)
    rw [Rat.div_mul_cancel (by grind)]
    grind

  · apply canR (show (0:Rat)<16 by grind)
    rw [Rat.div_mul_cancel (by grind)]
    grind

/-- Reduce the exact checker to its two graph obligations. In the
false branch the only obligation is the greedy partition price. -/
theorem starEndpoints {cl : Bool} {x K count width eta : Rat} {roots : Roots}
    (checked : (star cl x K count width e eta J β M roots).1 = true)
    (plain : μ ≤ J/2)
    (active : J < 3/10 → 2 < M →
      let k := 2/(1+rootVal roots.low)
      let high := rootVal roots.high
      let rate := k*(high+k*J/2)
      let point := starBand cl x K count width e eta k J ((M-1)*β) M (min J β/2)
      sq (rootVal roots.low) ≤ 1-J →
      e*(1+β/(2*(1-e)))+sq (k*J+eta)/4+β/2 ≤ sq high →
      0 ≤ b ∧ b ≤ min J β/2 ∧ μ ≤ firstMax J β M rate ∧
      ∀ i p s t, (point i p s t).1 = true →
        intervalPrice (min J β/2) b μ i i (point i p s t).2) :
    μ ≤ (star cl x K count width e eta J β M roots).2 := by
  by_cases act : J < 3/10 ∧ 2 < M
  · rw [star,if_pos act] at checked ⊢
    simp only [Bool.and_eq_true,decide_eq_true_eq] at checked
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨lo,hi⟩,u0⟩,u1⟩,u2⟩,u3⟩,u4⟩,u5⟩,u6⟩,
      u7⟩,u8⟩,u9⟩,u10⟩,u11⟩,u12⟩,u13⟩,u14⟩,u15⟩ := checked
    obtain ⟨low,high,one,each⟩ := active act.1 act.2 lo hi
    apply leMinCaps one
    apply collapse low high
    have w0 := each 0 roots.hi0 roots.tri0 roots.quad0 u0
    have w1 := each 1 roots.hi1 roots.tri1 roots.quad1 u1
    have w2 := each 2 roots.hi2 roots.tri2 roots.quad2 u2
    have w3 := each 3 roots.hi3 roots.tri3 roots.quad3 u3
    have w4 := each 4 roots.hi4 roots.tri4 roots.quad4 u4
    have w5 := each 5 roots.hi5 roots.tri5 roots.quad5 u5
    have w6 := each 6 roots.hi6 roots.tri6 roots.quad6 u6
    have w7 := each 7 roots.hi7 roots.tri7 roots.quad7 u7
    have w8 := each 8 roots.hi8 roots.tri8 roots.quad8 u8
    have w9 := each 9 roots.hi9 roots.tri9 roots.quad9 u9
    have w10 := each 10 roots.hi10 roots.tri10 roots.quad10 u10
    have w11 := each 11 roots.hi11 roots.tri11 roots.quad11 u11
    have w12 := each 12 roots.hi12 roots.tri12 roots.quad12 u12
    have w13 := each 13 roots.hi13 roots.tri13 roots.quad13 u13
    have w14 := each 14 roots.hi14 roots.tri14 roots.quad14 u14
    have w15 := each 15 roots.hi15 roots.tri15 roots.quad15 u15
    have a := intervalJoin (intervalJoin w0 w1 (by decide +kernel)) (intervalJoin w2 w3 (by decide +kernel)) (by decide +kernel)
    have f := intervalJoin (intervalJoin w4 w5 (by decide +kernel)) (intervalJoin w6 w7 (by decide +kernel)) (by decide +kernel)
    have g := intervalJoin (intervalJoin w8 w9 (by decide +kernel)) (intervalJoin w10 w11 (by decide +kernel)) (by decide +kernel)
    have h := intervalJoin (intervalJoin w12 w13 (by decide +kernel)) (intervalJoin w14 w15 (by decide +kernel)) (by decide +kernel)
    exact intervalJoin (intervalJoin a f (by decide +kernel)) (intervalJoin g h (by decide +kernel)) (by decide +kernel)
  · rw [star,if_neg act]
    exact plain

end FixGraph.Front.Replacement
set_option pp.fullNames true in
#print axioms FixGraph.Front.Replacement.starEndpoints
