/- Derived from RankSlope.lean in Robert F. Tilley Jr., G-14, Inc.,
A uniform cutoff of 1,900 for the Erdős–Gyárfás balanced-colouring conjecture,
v1.0, DOI 10.5281/zenodo.25251931. Apache-2.0, see ../RIGHTS.md.
Adapted imports and estimates for the three-row argument in the 1,760 proof. -/
import LowNewRankUse

/-! Split the direct estimate at its actual slope. In the light class
    a constant error per sender would be too large, so the final term
    below is linear in the actual normalized deficit. -/
noncomputable section
open Classical FixGraph FixGraph.Front FixGraph.Front.Replacement FixGraph.Front.Route
namespace Private617.Rank
set_option maxHeartbeats 4700000
set_option maxRecDepth 14000

/-- Taking the infimum of affine slope bounds over positive rationals
    needs no completion. This includes an identically zero cost. -/
theorem tightSlope {c Z w M : Rat} (pw : 0 ≤ w) (pm : 0 < M)
    (all : ∀ θ : Rat, 0 < θ → w ≤ θ*M → c ≤ θ*Z) :
    c*M ≤ w*Z := by
  by_cases p : 0 < w
  · have a : w/M*M=w := Rat.div_mul_cancel (by grind)
    have b : 0 < w/M := Rat.lt_of_mul_lt_mul_right (by grind) (Rat.le_of_lt pm)
    have h := Rat.mul_le_mul_of_nonneg_right (all (w/M) b (by grind)) (Rat.le_of_lt pm)
    have y := congrArg (fun t => t*Z) a
    grind
  have z : w=0 := by grind
  subst w
  have b : c ≤ 0 := by
    apply Classical.byContradiction
    intro bad
    have t := all 1 (by grind) (by grind)
    have v : 0 < 2*Z := by grind
    have x : c/(2*Z)*(2*Z)=c := Rat.div_mul_cancel (by grind)
    have q : 0 < c/(2*Z) := Rat.lt_of_mul_lt_mul_right (by grind) (Rat.le_of_lt v)
    have l := all (c/(2*Z)) q (Rat.le_of_lt (Rat.mul_pos q pm))
    grind
  have h := Rat.mul_le_mul_of_nonneg_right b (Rat.le_of_lt pm)
  grind

theorem slopeError {e E o m d X p R A B a b F : Rat}
    (pe : 0 ≤ e) (ce : e ≤ E) (po : 0 ≤ o) (om : o ≤ m)
    (pd : 0 ≤ d) (op : o ≤ p*d)
    (pa : 0 ≤ A) (pb : 0 ≤ B)
    (mx : 2*e*X ≤ d*(4*e+R))
    (ea : E*p ≤ a*A) (eb : 4*E+R ≤ 2*b*B)
    (sum : 0 ≤ a+b) (hi : (1+m+E)*(a+b) ≤ F) :
    (o*B+X*A)*(e*(1+o+e)) ≤ d*F*(A*B) := by
  have a₀ : e*o ≤ d*a*A := by
    have := Rat.mul_le_mul_of_nonneg_right ce po
    have := Rat.mul_le_mul_of_nonneg_left op (Rat.le_trans pe ce)
    have := Rat.mul_le_mul_of_nonneg_left ea pd
    grind
  have b₀ : e*X ≤ d*b*B := by
    have := Rat.mul_le_mul_of_nonneg_left (show 4*e+R ≤ 2*b*B by grind) pd
    grind
  have num : (o*B+X*A)*e ≤ d*(a+b)*(A*B) := by
    have := Rat.mul_le_mul_of_nonneg_right a₀ pb
    have := Rat.mul_le_mul_of_nonneg_right b₀ pa
    grind
  have p := Rat.mul_nonneg pa pb
  have := Rat.mul_le_mul_of_nonneg_right num (show 0 ≤ 1+o+e by grind)
  have := Rat.mul_le_mul_of_nonneg_left (show 1+o+e ≤ 1+m+E by grind)
    (Rat.mul_nonneg (Rat.mul_nonneg pd sum) p)
  have := Rat.mul_le_mul_of_nonneg_left hi (Rat.mul_nonneg pd p)
  grind

theorem lightSlope {c W e E o m v d X U p R A B a b θ F : Rat}
    (pe : 0 ≤ e) (ce : e ≤ E) (po : 0 ≤ o) (om : o ≤ m)
    (ov : o ≤ v) (px : 0 ≤ X) (xu : X ≤ U)
    (pd : 0 ≤ d) (op : o ≤ p*d)
    (pa : 0 < A) (pb : 0 < B) (pw : 0 ≤ W)
    (mx : 2*e*X ≤ d*(4*e+R))
    (ea : E*p ≤ a*A) (eb : 4*E+R ≤ 2*b*B)
    (sum : 0 ≤ a+b) (hi : (1+m+E)*(a+b) ≤ F)
    (sl : v*B+U*A ≤ θ*A*B)
    (all : ∀ t : Rat, 0 < t → o*B+X*A ≤ t*A*B → c ≤ t*(W+e*(1+o+e))) :
    c ≤ θ*W+d*F := by
  have pn := Rat.mul_pos pa pb
  have p₁ := Rat.le_of_lt pa
  have p₂ := Rat.le_of_lt pb
  have ww : 0 ≤ o*B+X*A := by
    have := Rat.mul_nonneg po p₂
    have := Rat.mul_nonneg px p₁
    grind
  have h := tightSlope (c:=c) (Z:=W+e*(1+o+e)) ww pn
    (fun t pt h => all t pt (by rw [Rat.mul_assoc]; exact h))
  have lim : o*B+X*A ≤ θ*A*B := by
    have := Rat.mul_le_mul_of_nonneg_right ov p₂
    have := Rat.mul_le_mul_of_nonneg_right xu p₁
    grind
  have g := Rat.mul_le_mul_of_nonneg_right lim pw
  have z := slopeError pe ce po om pd op p₁ p₂ mx ea eb sum hi
  apply Rat.le_of_mul_le_mul_right _ pn
  grind

variable {V : Type} [Space V]
variable {G : Graph V} {P : V → Prop} {π : V → V} {z : V → V → Rat}
variable {r : Int} {j i : V} {e : Rat}

theorem emptyCell (F : Frame G P r) (pi : P i) (pe : 0 < e)
    (nil : owned G P π e i ≤ 0) : missing G π e i = 0 := by
  have cl : clique G (cell π i) := by
    have sub (x : V) (hx : cell π i x) : sole G P i x := by
      apply Classical.byContradiction
      intro no
      have a : I (extra G P π i x) ≤ size (extra G P π i) :=
        single (fun v => nn (extra G P π i v)) x
      rw [pos (show extra G P π i x from ⟨hx,no⟩)] at a
      have b := Rat.intCast_le_intCast.mpr a
      rw [Rat.intCast_ofNat] at b
      have := Rat.mul_le_mul_of_nonneg_left b (Rat.le_of_lt pe)
      unfold owned at nil
      grind
    exact fun x y a b => F.rows i pi x y (sub x a) (sub y b)
  rw [missing,debt,cliqueVol cl,Int.sub_self,Rat.intCast_ofNat]
  grind

theorem actualLight (F : Frame G P r) (K : cap G (allV V) r)
    (pe : 0 < e) (unit : e*((r-1:Int):Rat)=1)
    (gate : Gates G P r (rawThreshold z e)) (w : cheapest G P π)
    (pi : P i) (pj : P j) (ij : i≠j)
    {J q E U p R A B a b m v θ err : Rat}
    (ce : e ≤ E) (dj : deficit G P r e j ≤ J) (strong : J < z i j) (lj : J < 1)
    (di : deficit G P r e i ≤ q)
    (om : owned G P π e i ≤ m) (ov : owned G P π e i ≤ v)
    (op : owned G P π e i ≤ p*deficit G P r e i)
    (lo : E ≤ U) (up : q*J+2*E*E ≤ (U-E)*(U-E))
    (rp : 0 ≤ R) (root : E*J ≤ R*R)
    (eqA : A=2*(z i j-J)) (eqB : B=1-J)
    (ea : E*p ≤ a*A) (eb : 4*E+R ≤ 2*b*B)
    (sum : 0 ≤ a+b) (hi : (1+m+E)*(a+b) ≤ err)
    (sl : v*B+U*A ≤ θ*A*B) :
    toll G P r (rawThreshold z e) π e i j ≤
      θ*(missing G π e i + deficit G P r e j*(deficit G P r e i-owned G P π e i))
        + deficit G P r e i*err := by
  subst A B
  have le := Rat.le_of_lt pe
  have pd := deficitPos F le pi
  have py := deficitPos F le pj
  have po := ownedPos G P π le i
  have pj' := Rat.le_trans py dj
  have tc := tollUpper F K gate w pj le i
  have pt := tollPos G P r (rawThreshold z e) π le i j
  have pw := principal (Rat.le_trans pt tc) (reservePos F π le i) py
    (by grind) (reserveEq w unit i)
  obtain ⟨X,h,all⟩ := actualCross F K pe unit gate w pi pj ij dj strong
  have xu := h.coarse le ce pd py di dj lo up
  rcases deficitGap F le pi with gap|gap
  · rw [gap,Rat.mul_zero] at op
    have o : owned G P π e i = 0 := by grind
    have m₀ := emptyCell F pi pe op
    rw [m₀] at tc
    rw [gap,m₀,o]
    grind
  have mx := h.error pe gap pj' dj rp
    (Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ce pj') root)
  exact lightSlope le ce po om ov h.1 xu pd op (by grind) (by grind) pw mx ea eb sum hi sl all

theorem actualHeavy (F : Frame G P r) (K : cap G (allV V) r)
    (pe : 0 < e) (unit : e*((r-1:Int):Rat)=1)
    (gate : Gates G P r (rawThreshold z e)) (w : cheapest G P π)
    (pi : P i) (pj : P j) (ij : i≠j)
    {J q E U A B m v θ err : Rat}
    (ce : e ≤ E) (dj : deficit G P r e j ≤ J) (strong : J < z i j) (lj : J < 1)
    (di : deficit G P r e i ≤ q)
    (om : owned G P π e i ≤ m) (ov : owned G P π e i ≤ v)
    (lo : E ≤ U) (up : q*J+2*E*E ≤ (U-E)*(U-E))
    (eqA : A=2*(z i j-J)) (eqB : B=1-J)
    (pt : 0 < θ) (sl : v*B+U*A ≤ θ*A*B)
    (hi : θ*E*(1+m+E) ≤ err) :
    toll G P r (rawThreshold z e) π e i j ≤
      θ*(missing G π e i + deficit G P r e j*(deficit G P r e i-owned G P π e i))
        + err := by
  subst A B
  have le := Rat.le_of_lt pe
  have po := ownedPos G P π le i
  obtain ⟨X,h,all⟩ := actualCross F K pe unit gate w pi pj ij dj strong
  have xu := h.coarse le ce (deficitPos F le pi) (deficitPos F le pj) di dj lo up
  have a := Rat.mul_le_mul_of_nonneg_right ov (show 0 ≤ 1-J by grind)
  have b := Rat.mul_le_mul_of_nonneg_right xu (show 0 ≤ 2*(z i j-J) by grind)
  have cost := all θ pt (by grind)
  have w₁ := Rat.mul_le_mul_of_nonneg_right ce (show 0 ≤ 1+owned G P π e i+e by grind)
  have w₂ := Rat.mul_le_mul_of_nonneg_left (show 1+owned G P π e i+e ≤ 1+m+E by grind)
    (Rat.le_trans le ce)
  have w₃ := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans w₁ w₂) (Rat.le_of_lt pt)
  grind

end Private617.Rank
#print axioms Private617.Rank.tightSlope
#print axioms Private617.Rank.slopeError
#print axioms Private617.Rank.actualLight
#print axioms Private617.Rank.actualHeavy
